module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Assembly.M2BulkCas
public import FormalResearch.JacobiEigenvectors.Assembly.BulkHalfStd
public import FormalResearch.JacobiEigenvectors.TheoremB.MirrorHyp

/-!
# Paper J, Milestone M2 (part 2b): `bulkPhase_casoratian_m1`

Proves the `BulkPhaseInputs.casoratian` field at `M ≤ 1` for the explicit M1 bulk Weber chains
`CL.chain = weberChain F CL.c (bulkWeberYExt F p X) (bulkG0 F p X)` and its mirror `CR`, with the
universal prefactor `pre = √(2 / π) * √h` and `c0 = √(2 / π) > 0`.

Combines:
* `weberChain_psiHat_phase_T` (`Assembly/M2BulkCas.lean`),
* `ampT_step_bound` and `ampT_sq_mul_sin` (`Assembly/M2BulkCas.lean`),
* `cas_pair` (`TheoremA/BulkLabelsCasArith.lean`),
* `thetaL_add_mirror` (`TheoremA/BulkPhasesKappa.lean`),
* uniform `C^1` bounds on `T`, `E_0`, and `θ = arccos(Q_0 / (2 √E_0))` on `[c', c + σ/2]`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.TheoremA

open Finset Set Filter Topology FormalResearch.JacobiEigenvectors.Setting
  FormalResearch.JacobiEigenvectors.Charts FormalResearch.JacobiEigenvectors.Engine

variable {Par : Type*} [TopologicalSpace Par]

/-! ### Elementary uniform bounds on `[c', c + σ/2]` -/

/-- Uniform positive lower bound `cT > 0` and `u`-Lipschitz bound `LT` for `T(u; X)` on `[c', c + σ/2]`. -/
private lemma bulk_T_lb_lip {F : SymbolFamily Par} {P : Set Par} {Jlo Jhi c' c σ : ℝ}
    (hK : IsCompact P) (hhyp : HypOn F P) (hreg : PrincipalReg F P 2)
    (hband : ∀ μ ∈ P, ∀ X ∈ Icc Jlo Jhi, F.bandLo μ < X ∧ X < F.bandHi μ)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L)
    (hoverlap : ∀ μ ∈ P, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X + σ ≤ c' ∧ c + σ < F.uPlus μ X) :
    ∃ cT LT : ℝ, 0 < cT ∧ 0 ≤ LT ∧
      (∀ μ ∈ P, ∀ X ∈ Icc Jlo Jhi, ∀ u ∈ Icc c' (c + σ / 2),
        cT ≤ Tfun F.L (F.G 0 μ) (F.B 0 μ) X u) ∧
      (∀ μ ∈ P, ∀ X ∈ Icc Jlo Jhi, ∀ u ∈ Icc c' (c + σ / 2), ∀ v ∈ Icc c' (c + σ / 2),
        |Tfun F.L (F.G 0 μ) (F.B 0 μ) X v - Tfun F.L (F.G 0 μ) (F.B 0 μ) X u| ≤ LT * |v - u|) := by
  obtain ⟨hc'0, hc'c, hσ0, hcσL⟩ := hgeom
  rcases P.eq_empty_or_nonempty with rfl | hPne
  · exact ⟨1, 0, one_pos, le_rfl, fun _ h => h.elim, fun _ h => h.elim⟩
  rcases (Icc Jlo Jhi).eq_empty_or_nonempty with hJemp | hJne
  · exact ⟨1, 0, one_pos, le_rfl, fun _ _ _ h => (hJemp ▸ h).elim, fun _ _ _ h => (hJemp ▸ h).elim⟩
  have hG0c : ContinuousOn (fun p : Par × ℝ => F.G 0 p.1 p.2) (P ×ˢ Icc 0 F.L) := by
    simpa only [iteratedDerivWithin_zero] using hreg.1.2 0 (Nat.zero_le _)
  have hB0c : ContinuousOn (fun p : Par × ℝ => F.B 0 p.1 p.2) (P ×ˢ Icc 0 F.L) := by
    simpa only [iteratedDerivWithin_zero] using hreg.2.2 0 (Nat.zero_le _)
  have hG1c : ContinuousOn (fun p : Par × ℝ => derivWithin (F.G 0 p.1) (Icc 0 F.L) p.2) (P ×ˢ Icc 0 F.L) := by
    simpa only [iteratedDerivWithin_one] using hreg.1.2 1 (by norm_num)
  have hB1c : ContinuousOn (fun p : Par × ℝ => derivWithin (F.B 0 p.1) (Icc 0 F.L) p.2) (P ×ˢ Icc 0 F.L) := by
    simpa only [iteratedDerivWithin_one] using hreg.2.2 1 (by norm_num)
  set Q := (P ×ˢ Icc Jlo Jhi) ×ˢ Icc c' (c + σ / 2)
  have hQ_comp : IsCompact Q := (hK.prod isCompact_Icc).prod isCompact_Icc
  have hQ_ne : Q.Nonempty := (hPne.prod hJne).prod ⟨c', le_rfl, by linarith⟩
  have hsub0L : Icc c' (c + σ / 2) ⊆ Icc 0 F.L := fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hT_cont : ContinuousOn (fun q : (Par × ℝ) × ℝ => Tfun F.L (F.G 0 q.1.1) (F.B 0 q.1.1) q.1.2 q.2) Q := by
    have hE : ContinuousOn (fun q : (Par × ℝ) × ℝ => 4 * (q.2 * (F.L - q.2)) * F.G 0 q.1.1 q.2) Q :=
      (by fun_prop : ContinuousOn (fun q : (Par × ℝ) × ℝ => 4 * (q.2 * (F.L - q.2))) Q).mul
        (hG0c.comp (by fun_prop : ContinuousOn (fun q : (Par × ℝ) × ℝ => (q.1.1, q.2)) Q) fun q hq => ⟨hq.1.1, hsub0L hq.2⟩)
    have hB : ContinuousOn (fun q : (Par × ℝ) × ℝ => F.B 0 q.1.1 q.2) Q :=
      hB0c.comp (by fun_prop : ContinuousOn (fun q : (Par × ℝ) × ℝ => (q.1.1, q.2)) Q) fun q hq => ⟨hq.1.1, hsub0L hq.2⟩
    exact (hE.sub (((by fun_prop : ContinuousOn (fun q : (Par × ℝ) × ℝ => q.1.2) Q).sub hB).pow 2)).congr
      fun q _ => by dsimp only [Pi.sub_apply, Pi.pow_apply]; unfold Tfun E0; ring
  obtain ⟨qmin, hqmin_mem, hqmin⟩ := hQ_comp.exists_isMinOn hQ_ne hT_cont
  set cT := Tfun F.L (F.G 0 qmin.1.1) (F.B 0 qmin.1.1) qmin.1.2 qmin.2
  have hcT_pos : 0 < cT := by
    have hp := bulk_uMinus_props hhyp hreg hband ⟨hc'0, hc'c, hσ0, hcσL⟩ hoverlap hqmin_mem.1.1 hqmin_mem.1.2
    exact hp.2.2.2.2.1 qmin.2 ⟨by linarith [hqmin_mem.2.1, (hoverlap _ hqmin_mem.1.1 _ hqmin_mem.1.2).1],
      by linarith [hqmin_mem.2.2, (hoverlap _ hqmin_mem.1.1 _ hqmin_mem.1.2).2]⟩
  -- Derivative `T'` continuous on `Q`, hence bounded by `LT`
  have hT'_cont : ContinuousOn (fun q : (Par × ℝ) × ℝ =>
      4 * ((F.L - 2 * q.2) * F.G 0 q.1.1 q.2 + q.2 * (F.L - q.2) * derivWithin (F.G 0 q.1.1) (Icc 0 F.L) q.2) +
        2 * (q.1.2 - F.B 0 q.1.1 q.2) * derivWithin (F.B 0 q.1.1) (Icc 0 F.L) q.2) Q := by
    have hG : ContinuousOn (fun q : (Par × ℝ) × ℝ => F.G 0 q.1.1 q.2) Q :=
      hG0c.comp (by fun_prop : ContinuousOn (fun q : (Par × ℝ) × ℝ => (q.1.1, q.2)) Q) fun q hq => ⟨hq.1.1, hsub0L hq.2⟩
    have hB : ContinuousOn (fun q : (Par × ℝ) × ℝ => F.B 0 q.1.1 q.2) Q :=
      hB0c.comp (by fun_prop : ContinuousOn (fun q : (Par × ℝ) × ℝ => (q.1.1, q.2)) Q) fun q hq => ⟨hq.1.1, hsub0L hq.2⟩
    have hG1 : ContinuousOn (fun q : (Par × ℝ) × ℝ => derivWithin (F.G 0 q.1.1) (Icc 0 F.L) q.2) Q :=
      hG1c.comp (by fun_prop : ContinuousOn (fun q : (Par × ℝ) × ℝ => (q.1.1, q.2)) Q) fun q hq => ⟨hq.1.1, hsub0L hq.2⟩
    have hB1 : ContinuousOn (fun q : (Par × ℝ) × ℝ => derivWithin (F.B 0 q.1.1) (Icc 0 F.L) q.2) Q :=
      hB1c.comp (by fun_prop : ContinuousOn (fun q : (Par × ℝ) × ℝ => (q.1.1, q.2)) Q) fun q hq => ⟨hq.1.1, hsub0L hq.2⟩
    have h1 : ContinuousOn (fun q : (Par × ℝ) × ℝ => (F.L - 2 * q.2)) Q := by fun_prop
    have h2 : ContinuousOn (fun q : (Par × ℝ) × ℝ => q.2 * (F.L - q.2)) Q := by fun_prop
    have h3 : ContinuousOn (fun q : (Par × ℝ) × ℝ => q.1.2) Q := by fun_prop
    exact (continuousOn_const.mul ((h1.mul hG).add (h2.mul hG1))).add
      ((continuousOn_const.mul (h3.sub hB)).mul hB1)
  obtain ⟨LT0, hLT0⟩ := hQ_comp.exists_bound_of_continuousOn hT'_cont
  set LT := max LT0 0
  refine ⟨cT, LT, hcT_pos, le_max_right _ _,
    fun μ hμ X hX u hu => isMinOn_iff.mp hqmin ((μ, X), u) ⟨⟨hμ, hX⟩, hu⟩, ?_⟩
  intro μ hμ X hX u hu v hv
  have hdiff : ∀ w ∈ Icc c' (c + σ / 2), HasDerivWithinAt (Tfun F.L (F.G 0 μ) (F.B 0 μ) X)
      (4 * ((F.L - 2 * w) * F.G 0 μ w + w * (F.L - w) * derivWithin (F.G 0 μ) (Icc 0 F.L) w) +
        2 * (X - F.B 0 μ w) * derivWithin (F.B 0 μ) (Icc 0 F.L) w) (Icc c' (c + σ / 2)) w := by
    intro w hw
    have hw0L := hsub0L hw
    have hGd := ((hreg.1.1 μ hμ).of_le (by norm_num)).differentiableOn one_ne_zero w hw0L |>.hasDerivWithinAt.mono hsub0L
    have hBd := ((hreg.2.1 μ hμ).of_le (by norm_num)).differentiableOn one_ne_zero w hw0L |>.hasDerivWithinAt.mono hsub0L
    have hE := (((hasDerivWithinAt_id w (Icc c' (c + σ / 2))).mul
      ((hasDerivWithinAt_id w (Icc c' (c + σ / 2))).const_sub F.L)).mul hGd).const_mul 4
    have hQ := ((hBd.const_sub X).pow 2)
    refine (hE.sub hQ).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.mul_apply, id_eq]; ring
  have hbd : ∀ w ∈ Icc c' (c + σ / 2),
      ‖4 * ((F.L - 2 * w) * F.G 0 μ w + w * (F.L - w) * derivWithin (F.G 0 μ) (Icc 0 F.L) w) +
        2 * (X - F.B 0 μ w) * derivWithin (F.B 0 μ) (Icc 0 F.L) w‖ ≤ LT := fun w hw =>
    (hLT0 ((μ, X), w) ⟨⟨hμ, hX⟩, hw⟩).trans (le_max_left _ _)
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hdiff hbd (convex_Icc _ _) hu hv
  simpa only [Real.norm_eq_abs] using hmv

/-- Uniform bounds on `E_0` and `bondA`: `cE ≤ E_0 ≤ ME` on `[c', c + σ/2]`, and
`|bondA p N n - √(E_0(u_n))| ≤ Ca * h * √(E_0(u_n))`. -/
private lemma bulk_bondA_approx {F : SymbolFamily Par} {P : Set Par} {c' c σ : ℝ} {Kidx r : ℕ}
    (hK : IsCompact P) (hhyp : HypOn F P) (hreg : PrincipalReg F P 2) (hEK : EK F P Kidx r)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L) :
    ∃ cE ME Ca h0 : ℝ, 0 < cE ∧ cE ≤ ME ∧ 0 ≤ Ca ∧ 0 < h0 ∧
      (∀ μ ∈ P, ∀ u ∈ Icc c' (c + σ / 2), cE ≤ E0 F.L (F.G 0 μ) u ∧ E0 F.L (F.G 0 μ) u ≤ ME) ∧
      (∀ μ ∈ P, ∀ N : ℕ, F.step N ≤ h0 → ∀ n : ℤ, 0 ≤ n → n < N →
        c' ≤ uNode (F.step N) n → uNode (F.step N) n ≤ c →
          |F.bondA μ N n - Real.sqrt (E0 F.L (F.G 0 μ) (uNode (F.step N) n))|
            ≤ Ca * F.step N * Real.sqrt (E0 F.L (F.G 0 μ) (uNode (F.step N) n))) := by
  obtain ⟨hc'0, hc'c, hσ0, hcσL⟩ := hgeom
  obtain ⟨gstar, hHg⟩ := hhyp
  have hG0c : ContinuousOn (fun p : Par × ℝ => F.G 0 p.1 p.2) (P ×ˢ Icc 0 F.L) := by
    simpa only [iteratedDerivWithin_zero] using hreg.1.2 0 (Nat.zero_le _)
  have hG1c : ContinuousOn (fun p : Par × ℝ => derivWithin (F.G 0 p.1) (Icc 0 F.L) p.2) (P ×ˢ Icc 0 F.L) := by
    simpa only [iteratedDerivWithin_one] using hreg.1.2 1 (by norm_num)
  obtain ⟨MG0, hMG0⟩ := (hK.prod (isCompact_Icc (a := (0 : ℝ)) (b := F.L))).exists_bound_of_continuousOn hG0c
  obtain ⟨MG1, hMG1⟩ := (hK.prod (isCompact_Icc (a := (0 : ℝ)) (b := F.L))).exists_bound_of_continuousOn hG1c
  set MG := max MG0 1
  set MG' := max MG1 0
  have hMG_pos : 0 < MG := lt_of_lt_of_le one_pos (le_max_right _ _)
  -- Higher even jets bounded by `Mjet` on `P × [0, L]`
  have hjet_bd : ∃ Mj : ℝ, 0 ≤ Mj ∧ ∀ μ ∈ P, ∀ N : ℕ, F.step N ≤ 1 → ∀ s ∈ Icc 0 F.L,
      |F.Gh μ (F.step N) s - F.G 0 μ s| ≤ Mj * F.step N ^ 2 := by
    obtain ⟨CR, hCR⟩ := hEK.rem
    have hterms : ∀ j ∈ Finset.Icc 1 Kidx, ∃ Cj : ℝ, 0 ≤ Cj ∧ ∀ μ ∈ P, ∀ s ∈ Icc 0 F.L, |F.G (2 * j) μ s| ≤ Cj := by
      intro j hj
      have hjK : j ≤ Kidx := (Finset.mem_Icc.mp hj).2
      have hc : ContinuousOn (fun p : Par × ℝ => F.G (2 * j) p.1 p.2) (P ×ˢ Icc 0 F.L) := by
        simpa only [iteratedDerivWithin_zero] using (hEK.reg j hjK).1.2 0 (Nat.zero_le _)
      obtain ⟨Cj, hCj⟩ := (hK.prod (isCompact_Icc (a := (0 : ℝ)) (b := F.L))).exists_bound_of_continuousOn hc
      exact ⟨max Cj 0, le_max_right _ _, fun μ hμ s hs => by
        rw [← Real.norm_eq_abs]; exact (hCj (μ, s) ⟨hμ, hs⟩).trans (le_max_left _ _)⟩
    choose Cj hCj0 hCj using fun j : Finset.Icc 1 Kidx => hterms j.1 j.2
    refine ⟨max CR 0 + ∑ j : Finset.Icc 1 Kidx, Cj j,
      add_nonneg (le_max_right _ _) (Finset.sum_nonneg fun j _ => hCj0 j), fun μ hμ N hN1 s hs => ?_⟩
    have hh0 : 0 ≤ F.step N := (FormalResearch.JB.stepSize_pos F.L_pos N).le
    have hrem := (hCR μ hμ N s hs).1
    have hpowR : F.step N ^ max (2 * Kidx + 1) 2 ≤ F.step N ^ 2 :=
      pow_le_pow_of_le_one hh0 hN1 (le_max_right _ _)
    have hsplit : ∑ j ∈ range (Kidx + 1), F.step N ^ (2 * j) * F.G (2 * j) μ s =
        F.G 0 μ s + ∑ j ∈ Finset.Icc 1 Kidx, F.step N ^ (2 * j) * F.G (2 * j) μ s := by
      rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos Kidx)]
      simp only [pow_zero, one_mul, mul_zero]
      congr 1
    have hsum_le : |∑ j ∈ Finset.Icc 1 Kidx, F.step N ^ (2 * j) * F.G (2 * j) μ s| ≤
        (∑ j : Finset.Icc 1 Kidx, Cj j) * F.step N ^ 2 := by
      calc |∑ j ∈ Finset.Icc 1 Kidx, F.step N ^ (2 * j) * F.G (2 * j) μ s|
          ≤ ∑ j ∈ Finset.Icc 1 Kidx, |F.step N ^ (2 * j) * F.G (2 * j) μ s| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Finset.Icc 1 Kidx, |F.step N ^ (2 * j.1) * F.G (2 * j.1) μ s| := (Finset.sum_coe_sort _ _).symm
        _ ≤ ∑ j : Finset.Icc 1 Kidx, Cj j * F.step N ^ 2 := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_of_nonneg (pow_nonneg hh0 _)]
            have hj1 : 1 ≤ j.1 := (Finset.mem_Icc.mp j.2).1
            have hp : F.step N ^ (2 * j.1) ≤ F.step N ^ 2 := pow_le_pow_of_le_one hh0 hN1 (by omega)
            calc F.step N ^ (2 * j.1) * |F.G (2 * j.1) μ s| ≤ F.step N ^ 2 * Cj j :=
                  mul_le_mul hp (hCj j μ hμ s hs) (abs_nonneg _) (sq_nonneg _)
              _ = Cj j * F.step N ^ 2 := mul_comm _ _
        _ = (∑ j : Finset.Icc 1 Kidx, Cj j) * F.step N ^ 2 := (Finset.sum_mul _ _ _).symm
    have hsub : F.Gh μ (F.step N) s - F.G 0 μ s =
        (F.Gh μ (F.step N) s - ∑ j ∈ range (Kidx + 1), F.step N ^ (2 * j) * F.G (2 * j) μ s) +
          ∑ j ∈ Finset.Icc 1 Kidx, F.step N ^ (2 * j) * F.G (2 * j) μ s := by rw [hsplit]; ring
    rw [hsub]
    calc |_| ≤ |F.Gh μ (F.step N) s - ∑ j ∈ range (Kidx + 1), F.step N ^ (2 * j) * F.G (2 * j) μ s| +
            |∑ j ∈ Finset.Icc 1 Kidx, F.step N ^ (2 * j) * F.G (2 * j) μ s| := abs_add_le _ _
      _ ≤ CR * F.step N ^ max (2 * Kidx + 1) 2 + (∑ j : Finset.Icc 1 Kidx, Cj j) * F.step N ^ 2 :=
            add_le_add hrem hsum_le
      _ ≤ max CR 0 * F.step N ^ 2 + (∑ j : Finset.Icc 1 Kidx, Cj j) * F.step N ^ 2 :=
            add_le_add ((mul_le_mul_of_nonneg_right (le_max_left CR 0) (pow_nonneg hh0 _)).trans
              (mul_le_mul_of_nonneg_left hpowR (le_max_right CR 0))) le_rfl
      _ = (max CR 0 + ∑ j : Finset.Icc 1 Kidx, Cj j) * F.step N ^ 2 := by ring
  obtain ⟨Mj, hMj0, hMj⟩ := hjet_bd
  rcases P.eq_empty_or_nonempty with rfl | ⟨μ0, hμ0⟩
  · exact ⟨1, 1, 0, 1, one_pos, le_rfl, le_rfl, one_pos, fun _ h => h.elim, fun _ h => h.elim⟩
  have hgpos : 0 < gstar := (hHg μ0 hμ0).gstar_pos
  set cE : ℝ := c' * (F.L - (c + σ / 2)) * gstar
  have hcE_pos : 0 < cE := by
    have : 0 < F.L - (c + σ / 2) := by linarith
    positivity
  set ME : ℝ := max cE (F.L ^ 2 * MG)
  have hcE_le_ME : cE ≤ ME := le_max_left _ _
  set LE : ℝ := F.L * MG + F.L ^ 2 * MG'
  have hMG0_nn : 0 ≤ MG := hMG_pos.le
  have hMG1_nn : 0 ≤ MG' := le_max_right _ _
  have hLE0 : 0 ≤ LE := add_nonneg (mul_nonneg F.L_pos.le hMG0_nn) (mul_nonneg (sq_nonneg _) hMG1_nn)
  set Ca : ℝ := (LE / 2 + F.L ^ 2 * Mj) / cE
  refine ⟨cE, ME, Ca, min 1 (min (σ / 2) (cE / (2 * (LE + F.L ^ 2 * Mj + 1)))),
    hcE_pos, hcE_le_ME, by positivity,
    lt_min one_pos (lt_min (half_pos hσ0) (by positivity)), ?_, ?_⟩
  · intro μ hμ u hu
    have hu0L : u ∈ Icc 0 F.L := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hGlb : gstar ≤ F.G 0 μ u := (hHg μ hμ).G0_lb u hu0L
    have hGub : F.G 0 μ u ≤ MG :=
      ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hMG0 (μ, u) ⟨hμ, hu0L⟩)).trans (le_max_left _ _)
    unfold E0
    constructor
    · have h1 : c' * (F.L - (c + σ / 2)) ≤ u * (F.L - u) :=
        mul_le_mul hu.1 (by linarith [hu.2]) (by linarith) (by linarith [hu.1])
      exact mul_le_mul h1 hGlb hgpos.le (by nlinarith [hu.1, hu.2])
    · refine le_trans ?_ (le_max_right cE _)
      have h1 : u * (F.L - u) ≤ F.L ^ 2 := by nlinarith [hu0L.1, hu0L.2]
      exact mul_le_mul h1 hGub (by linarith) (by positivity)
  · intro μ hμ N hstep n hn0 hnN hun1 hun2
    have hhpos : 0 < F.step N := FormalResearch.JB.stepSize_pos F.L_pos N
    have hh1 : F.step N ≤ 1 := hstep.trans (min_le_left _ _)
    have hhσ : F.step N ≤ σ / 2 := hstep.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hhE : F.step N ≤ cE / (2 * (LE + F.L ^ 2 * Mj + 1)) := hstep.trans ((min_le_right _ _).trans (min_le_right _ _))
    set h := F.step N
    set u := uNode h n
    set s := sNode h n
    have hsu : s = u + h / 2 := by dsimp only [s, u, sNode, uNode]; ring
    have hu_mem : u ∈ Icc c' (c + σ / 2) := ⟨hun1, by linarith⟩
    have hs_mem : s ∈ Icc c' (c + σ / 2) := ⟨by linarith [hun1, hhpos], by linarith [hun2, hhσ]⟩
    have hu0L : u ∈ Icc 0 F.L := ⟨by linarith [hu_mem.1], by linarith [hu_mem.2]⟩
    have hs0L : s ∈ Icc 0 F.L := ⟨by linarith [hs_mem.1], by linarith [hs_mem.2]⟩
    have hEu_ge : cE ≤ E0 F.L (F.G 0 μ) u := by
      have h1 : c' * (F.L - (c + σ / 2)) ≤ u * (F.L - u) :=
        mul_le_mul hu_mem.1 (by linarith [hu_mem.2]) (by linarith) (by linarith [hu_mem.1])
      exact mul_le_mul h1 ((hHg μ hμ).G0_lb u hu0L) hgpos.le (by nlinarith [hu_mem.1, hu_mem.2])
    have hEu_pos : 0 < E0 F.L (F.G 0 μ) u := lt_of_lt_of_le hcE_pos hEu_ge
    -- `|E_0(s) - E_0(u)| ≤ LE * (h / 2)`
    have hE0_lip : |E0 F.L (F.G 0 μ) s - E0 F.L (F.G 0 μ) u| ≤ LE * (h / 2) := by
      have hdiff : ∀ w ∈ Icc 0 F.L, HasDerivWithinAt (E0 F.L (F.G 0 μ))
          ((F.L - 2 * w) * F.G 0 μ w + w * (F.L - w) * derivWithin (F.G 0 μ) (Icc 0 F.L) w) (Icc 0 F.L) w := by
        intro w hw
        have hGd := ((hreg.1.1 μ hμ).of_le (by norm_num)).differentiableOn one_ne_zero w hw |>.hasDerivWithinAt
        have h1 := ((hasDerivWithinAt_id w (Icc 0 F.L)).mul
          ((hasDerivWithinAt_id w (Icc 0 F.L)).const_sub F.L)).mul hGd
        refine h1.congr_deriv ?_
        simp only [Pi.mul_apply, id_eq]; ring
      have hbd : ∀ w ∈ Icc 0 F.L,
          ‖(F.L - 2 * w) * F.G 0 μ w + w * (F.L - w) * derivWithin (F.G 0 μ) (Icc 0 F.L) w‖ ≤ LE := by
        intro w hw
        rw [Real.norm_eq_abs]
        have h1 : |F.L - 2 * w| ≤ F.L := by rw [abs_le]; constructor <;> linarith [hw.1, hw.2]
        have h2 : |F.G 0 μ w| ≤ MG := by
          rw [← Real.norm_eq_abs]; exact (hMG0 (μ, w) ⟨hμ, hw⟩).trans (le_max_left _ _)
        have h3 : |w * (F.L - w)| ≤ F.L ^ 2 := by
          rw [abs_of_nonneg (mul_nonneg hw.1 (by linarith [hw.2]))]; nlinarith [hw.1, hw.2]
        have h4 : |derivWithin (F.G 0 μ) (Icc 0 F.L) w| ≤ MG' := by
          rw [← Real.norm_eq_abs]; exact (hMG1 (μ, w) ⟨hμ, hw⟩).trans (le_max_left _ _)
        calc |(F.L - 2 * w) * F.G 0 μ w + w * (F.L - w) * derivWithin (F.G 0 μ) (Icc 0 F.L) w|
            ≤ |(F.L - 2 * w) * F.G 0 μ w| + |w * (F.L - w) * derivWithin (F.G 0 μ) (Icc 0 F.L) w| := abs_add_le _ _
          _ = |F.L - 2 * w| * |F.G 0 μ w| + |w * (F.L - w)| * |derivWithin (F.G 0 μ) (Icc 0 F.L) w| := by rw [abs_mul, abs_mul]
          _ ≤ F.L * MG + F.L ^ 2 * MG' := add_le_add (mul_le_mul h1 h2 (abs_nonneg _) F.L_pos.le)
                (mul_le_mul h3 h4 (abs_nonneg _) (sq_nonneg _))
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hdiff hbd (convex_Icc _ _) hu0L hs0L
      rw [Real.norm_eq_abs, Real.norm_eq_abs, show s - u = h / 2 by linarith, abs_of_pos (half_pos hhpos)] at hmv
      exact hmv
    -- `|entryE - E_0(s)| ≤ F.L² * Mj * h² ≤ F.L² * Mj * h`
    have hEn_diff : |F.entryE μ N n - E0 F.L (F.G 0 μ) s| ≤ F.L ^ 2 * Mj * h := by
      have hEn : F.entryE μ N n - E0 F.L (F.G 0 μ) s = s * (F.L - s) * (F.Gh μ h s - F.G 0 μ s) := by
        unfold SymbolFamily.entryE E0; ring
      rw [hEn, abs_mul, abs_of_nonneg (mul_nonneg hs0L.1 (by linarith [hs0L.2]))]
      have h1 : s * (F.L - s) ≤ F.L ^ 2 := by nlinarith [hs0L.1, hs0L.2]
      have h2 : |F.Gh μ h s - F.G 0 μ s| ≤ Mj * h ^ 2 := hMj μ hμ N hh1 s hs0L
      have h3 : h ^ 2 ≤ h := by nlinarith only [hhpos, hh1]
      calc s * (F.L - s) * |F.Gh μ h s - F.G 0 μ s| ≤ F.L ^ 2 * (Mj * h ^ 2) :=
            mul_le_mul h1 h2 (abs_nonneg _) (sq_nonneg _)
        _ ≤ F.L ^ 2 * (Mj * h) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hMj0) (sq_nonneg _)
        _ = F.L ^ 2 * Mj * h := by ring
    have hEtot : |F.entryE μ N n - E0 F.L (F.G 0 μ) u| ≤ (LE / 2 + F.L ^ 2 * Mj) * h := by
      have htri : |F.entryE μ N n - E0 F.L (F.G 0 μ) u| ≤
          |F.entryE μ N n - E0 F.L (F.G 0 μ) s| + |E0 F.L (F.G 0 μ) s - E0 F.L (F.G 0 μ) u| := by
        rw [show F.entryE μ N n - E0 F.L (F.G 0 μ) u =
          (F.entryE μ N n - E0 F.L (F.G 0 μ) s) + (E0 F.L (F.G 0 μ) s - E0 F.L (F.G 0 μ) u) by ring]
        exact abs_add_le _ _
      linarith
    have hEn_pos : 0 < F.entryE μ N n := by
      have h1 : (LE / 2 + F.L ^ 2 * Mj) * h ≤ cE / 2 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (LE + F.L ^ 2 * Mj + 1))).mp hhE
        nlinarith [hLE0, hMj0, hhpos]
      linarith [(abs_le.mp hEtot).1, hEu_ge]
    -- `|√a - √b| = |a - b| / (√a + √b) ≤ |a - b| / √b = (|a - b| / b) * √b`
    have hbond : F.bondA μ N n = Real.sqrt (F.entryE μ N n) := by
      unfold SymbolFamily.bondA; simp only [hn0, hnN, and_self, ↓reduceIte]
    rw [hbond]
    have hsq_diff : |Real.sqrt (F.entryE μ N n) - Real.sqrt (E0 F.L (F.G 0 μ) u)| *
        (Real.sqrt (F.entryE μ N n) + Real.sqrt (E0 F.L (F.G 0 μ) u)) =
        |F.entryE μ N n - E0 F.L (F.G 0 μ) u| := by
      rw [← abs_of_pos (add_pos (Real.sqrt_pos.mpr hEn_pos) (Real.sqrt_pos.mpr hEu_pos)), ← abs_mul]
      congr 1
      have h1 := Real.mul_self_sqrt hEn_pos.le
      have h2 := Real.mul_self_sqrt hEu_pos.le
      nlinarith
    have hsq_le : |Real.sqrt (F.entryE μ N n) - Real.sqrt (E0 F.L (F.G 0 μ) u)| ≤
        |F.entryE μ N n - E0 F.L (F.G 0 μ) u| / Real.sqrt (E0 F.L (F.G 0 μ) u) := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hEu_pos)]
      calc |Real.sqrt (F.entryE μ N n) - Real.sqrt (E0 F.L (F.G 0 μ) u)| * Real.sqrt (E0 F.L (F.G 0 μ) u)
          ≤ |Real.sqrt (F.entryE μ N n) - Real.sqrt (E0 F.L (F.G 0 μ) u)| *
              (Real.sqrt (F.entryE μ N n) + Real.sqrt (E0 F.L (F.G 0 μ) u)) :=
            mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg (F.entryE μ N n)]) (abs_nonneg _)
        _ = |F.entryE μ N n - E0 F.L (F.G 0 μ) u| := hsq_diff
    calc |Real.sqrt (F.entryE μ N n) - Real.sqrt (E0 F.L (F.G 0 μ) u)|
        ≤ |F.entryE μ N n - E0 F.L (F.G 0 μ) u| / Real.sqrt (E0 F.L (F.G 0 μ) u) := hsq_le
      _ ≤ ((LE / 2 + F.L ^ 2 * Mj) * h) / Real.sqrt (E0 F.L (F.G 0 μ) u) :=
            div_le_div_of_nonneg_right hEtot (Real.sqrt_nonneg _)
      _ = ((LE / 2 + F.L ^ 2 * Mj) * h / E0 F.L (F.G 0 μ) u) * Real.sqrt (E0 F.L (F.G 0 μ) u) := by
            field_simp [(Real.sqrt_pos.mpr hEu_pos).ne']
            rw [Real.sq_sqrt hEu_pos.le]
      _ ≤ ((LE / 2 + F.L ^ 2 * Mj) * h / cE) * Real.sqrt (E0 F.L (F.G 0 μ) u) := by
            gcongr
      _ = Ca * h * Real.sqrt (E0 F.L (F.G 0 μ) u) := by dsimp only [Ca]; ring

/-! ### Main theorem: `BulkPhaseInputs.casoratian` at `M ≤ 1` -/

set_option maxHeartbeats 400000 in
/-- **`BulkPhaseInputs.casoratian` at `M ≤ 1`** for the explicit M1 bulk Weber chains `CL`, `CR`,
with universal prefactor `pre = √(2 / π) * √h` (`c0 = √(2 / π) > 0`). -/
theorem bulkPhase_casoratian_m1 {F : SymbolFamily (Par × ℝ)} {P : Set (Par × ℝ)} {K : Set Par}
    {t0 Jlo Jhi : ℝ} {M Kidx r : ℕ} (hM1 : M ≤ 1)
    {CL : BulkWeberChart F P Jlo Jhi (max M 1) pcU pcV}
    {CR : BulkWeberChart (mirrorFamily F) P Jlo Jhi (max M 1) pcU pcV}
    (hP : ∀ μ ∈ K, ∀ t ∈ Icc (-t0) t0, (μ, t) ∈ P)
    (hK : IsCompact P) (hH : HypOn F P) (hR5 : PrincipalReg F P 5) (hEK : EK F P Kidx r)
    (hband : ∀ p ∈ P, ∀ X ∈ Icc Jlo Jhi, F.bandLo p < X ∧ X < F.bandHi p)
    (hcoup : CR.c = F.L - CL.c' ∧ CR.c' = F.L - CL.c)
    (hchL : ∀ p X N, CL.chain p X N =
      weberChain F CL.c (bulkWeberYExt F p X) (bulkG0 F p X) (weberPP F p N) (weberQQ F p N X) p X N)
    (hchR : ∀ p X N, CR.chain p X N =
      weberChain (mirrorFamily F) CR.c (bulkWeberYExt (mirrorFamily F) p X) (bulkG0 (mirrorFamily F) p X)
        (weberPP (mirrorFamily F) p N) (weberQQ (mirrorFamily F) p N X) p X N)
    {Sigma : Par → ℕ → ℝ → ℝ → ℝ}
    (hS0 : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, ∀ t ∈ Icc (-t0) t0, Sigma μ 0 X t = actionS0 F (μ, t) X)
    (hS1 : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, ∀ t ∈ Icc (-t0) t0, Sigma μ 1 X t = 0) :
    ∃ Ccas c0 N0 : ℝ, 0 < c0 ∧ ∀ μ ∈ K, ∀ t ∈ Icc (-t0) t0, ∀ X ∈ Icc Jlo Jhi, ∀ N : ℕ, N0 ≤ N →
      ∃ pre : ℝ, c0 * Real.sqrt (F.step N) ≤ pre ∧ ∀ n : ℤ, 0 ≤ n → n < N →
        CL.c' ≤ uNode (F.step N) n → uNode (F.step N) n ≤ CL.c →
        |F.bondA (μ, t) N n * (CL.psiHatL (μ, t) X N n * CR.psiHatL (μ, t) X N ((N : ℤ) - (n + 1)) -
            CL.psiHatL (μ, t) X N (n + 1) * CR.psiHatL (μ, t) X N ((N : ℤ) - n))
          - pre * Real.sin ((∑ j ∈ range (M + 1), F.step N ^ j * Sigma μ j X t) / F.step N - Real.pi / 2)|
          ≤ Ccas * F.step N ^ (max M 1) * pre := by
  have hmax1 : max M 1 = 1 := by omega
  have hR2 : PrincipalReg F P 2 := principalReg_mono hR5 (by norm_num)
  obtain ⟨hc'L, hc'cL, hσL, hcσL, -, -, -, -, -, -⟩ := CL.consts_pos
  obtain ⟨hc'R, hc'cR, hσR, hcσR, -, -, -, -, -, -⟩ := CR.consts_pos
  have hσ_min : 0 < min CL.σ CR.σ := lt_min hσL hσR
  -- Left and right `weberChain` phase asymptotics
  obtain ⟨EL, h0L, hEL0, hh0L, hphL⟩ := weberChain_psiHat_phase_T hK hH hR5 hband
    ⟨hc'L, hc'cL, hσL, hcσL⟩ (fun p hp X hX => ⟨(CL.overlap_in_well p hp X hX).1, by linarith [(CL.overlap_in_well p hp X hX).2]⟩)
  have hR5M : PrincipalReg (mirrorFamily F) P 5 :=
    FormalResearch.JacobiEigenvectors.TheoremB.principalReg_mirror hR5
  have hbandM : ∀ p ∈ P, ∀ X ∈ Icc Jlo Jhi, (mirrorFamily F).bandLo p < X ∧ X < (mirrorFamily F).bandHi p := by
    intro p hp X hX
    rw [bandLo_mirror', bandHi_mirror']
    exact hband p hp X hX
  obtain ⟨ER, h0R, hER0, hh0R, hphR⟩ := weberChain_psiHat_phase_T hK (FormalResearch.JacobiEigenvectors.TheoremB.hypOn_mirror hH) hR5M hbandM
    ⟨hc'R, hc'cR, hσR, hcσR⟩ (fun p hp X hX => ⟨(CR.overlap_in_well p hp X hX).1, by linarith [(CR.overlap_in_well p hp X hX).2]⟩)
  -- Uniform bounds on `T` and `bondA`
  obtain ⟨cT, LT, hcT_pos, hLT0, hT_lb, hT_lip⟩ :=
    bulk_T_lb_lip hK hH hR2 hband ⟨hc'L, hc'cL, hσL, hcσL⟩
      (fun p hp X hX => ⟨(CL.overlap_in_well p hp X hX).1, by linarith [(CL.overlap_in_well p hp X hX).2]⟩)
  obtain ⟨cE, ME, Ca, h0A, hcE_pos, hcE_ME, hCa0, hh0A, hE_bd, hA_approx⟩ :=
    bulk_bondA_approx hK hH hR2 hEK ⟨hc'L, hc'cL, hσL, hcσL⟩
  -- Uniform Lipschitz bound `Lθ` on `θ(u) = arccos((X - B_0(u)) / (2 √E_0(u)))` on `[c', c + σ/2]`
  have hθ_lip : ∃ Lθ : ℝ, 0 ≤ Lθ ∧ ∀ p ∈ P, ∀ X ∈ Icc Jlo Jhi, ∀ u ∈ Icc CL.c' (CL.c + CL.σ / 2),
      ∀ v ∈ Icc CL.c' (CL.c + CL.σ / 2),
        |Real.arccos ((X - F.B 0 p v) / (2 * Real.sqrt (E0 F.L (F.G 0 p) v))) -
          Real.arccos ((X - F.B 0 p u) / (2 * Real.sqrt (E0 F.L (F.G 0 p) u)))| ≤ Lθ * |v - u| := by
    have hB0c : ContinuousOn (fun q : (Par × ℝ) × ℝ => F.B 0 q.1 q.2) (P ×ˢ Icc 0 F.L) := by
      simpa only [iteratedDerivWithin_zero] using hR2.2.2 0 (Nat.zero_le _)
    have hB1c : ContinuousOn (fun q : (Par × ℝ) × ℝ => derivWithin (F.B 0 q.1) (Icc 0 F.L) q.2) (P ×ˢ Icc 0 F.L) := by
      simpa only [iteratedDerivWithin_one] using hR2.2.2 1 (by norm_num)
    have hG0c : ContinuousOn (fun q : (Par × ℝ) × ℝ => F.G 0 q.1 q.2) (P ×ˢ Icc 0 F.L) := by
      simpa only [iteratedDerivWithin_zero] using hR2.1.2 0 (Nat.zero_le _)
    have hG1c : ContinuousOn (fun q : (Par × ℝ) × ℝ => derivWithin (F.G 0 q.1) (Icc 0 F.L) q.2) (P ×ˢ Icc 0 F.L) := by
      simpa only [iteratedDerivWithin_one] using hR2.1.2 1 (by norm_num)
    obtain ⟨MB0, hMB0⟩ := (hK.prod (isCompact_Icc (a := (0 : ℝ)) (b := F.L))).exists_bound_of_continuousOn hB0c
    obtain ⟨MB1, hMB1⟩ := (hK.prod (isCompact_Icc (a := (0 : ℝ)) (b := F.L))).exists_bound_of_continuousOn hB1c
    obtain ⟨MG0, hMG0⟩ := (hK.prod (isCompact_Icc (a := (0 : ℝ)) (b := F.L))).exists_bound_of_continuousOn hG0c
    obtain ⟨MG1, hMG1⟩ := (hK.prod (isCompact_Icc (a := (0 : ℝ)) (b := F.L))).exists_bound_of_continuousOn hG1c
    have hME_pos : 0 < ME := lt_of_lt_of_le hcE_pos hcE_ME
    set MX : ℝ := max |Jlo| |Jhi|
    have hMX0 : 0 ≤ MX := le_trans (abs_nonneg _) (le_max_left _ _)
    have hMB0_nn : 0 ≤ max MB0 0 := le_max_right _ _
    have hMB1_nn : 0 ≤ max MB1 0 := le_max_right _ _
    have hMG0_nn : 0 ≤ max MG0 0 := le_max_right _ _
    have hMG1_nn : 0 ≤ max MG1 0 := le_max_right _ _
    set Mnum : ℝ := max MB1 0 * (2 * Real.sqrt ME) +
      (MX + max MB0 0) * ((F.L * max MG0 0 + F.L ^ 2 * max MG1 0) / Real.sqrt cE)
    have hE1_nn : 0 ≤ F.L * max MG0 0 + F.L ^ 2 * max MG1 0 :=
      add_nonneg (mul_nonneg F.L_pos.le hMG0_nn) (mul_nonneg (sq_nonneg _) hMG1_nn)
    have hMnum0 : 0 ≤ Mnum := add_nonneg (mul_nonneg hMB1_nn (by positivity))
      (mul_nonneg (add_nonneg hMX0 hMB0_nn) (div_nonneg hE1_nn (Real.sqrt_nonneg _)))
    set Lw : ℝ := Mnum / (4 * cE)
    have hLw0 : 0 ≤ Lw := by positivity
    set Lθ : ℝ := Lw * (2 * Real.sqrt ME / Real.sqrt cT)
    refine ⟨Lθ, by positivity, fun p hp X hX u hu v hv => ?_⟩
    have hsub0L : Icc CL.c' (CL.c + CL.σ / 2) ⊆ Icc 0 F.L := fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩
    -- `w(x) = (X - B_0(x)) / (2 √E_0(x))` has `|w(x)| ≤ √(1 - cT / (4 ME)) < 1` and `|w'(x)| ≤ Lw`
    have hw_bd : ∀ x ∈ Icc CL.c' (CL.c + CL.σ / 2), 1 - ((X - F.B 0 p x) / (2 * Real.sqrt (E0 F.L (F.G 0 p) x))) ^ 2 ≥ cT / (4 * ME) := by
      intro x hx
      have hEx := hE_bd p hp x hx
      have hTx := hT_lb p hp X hX x hx
      have hEx_pos : 0 < E0 F.L (F.G 0 p) x := lt_of_lt_of_le hcE_pos hEx.1
      have heq : 1 - ((X - F.B 0 p x) / (2 * Real.sqrt (E0 F.L (F.G 0 p) x))) ^ 2 =
          Tfun F.L (F.G 0 p) (F.B 0 p) X x / (4 * E0 F.L (F.G 0 p) x) := by
        rw [div_pow, mul_pow, Real.sq_sqrt hEx_pos.le]; unfold Tfun; field_simp; ring
      rw [heq]
      exact div_le_div₀ (by linarith) hTx (by positivity) (by linarith [hEx.2])
    have hw_lip : ∀ x ∈ Icc CL.c' (CL.c + CL.σ / 2),
        HasDerivWithinAt (fun y => (X - F.B 0 p y) / (2 * Real.sqrt (E0 F.L (F.G 0 p) y)))
          ((-derivWithin (F.B 0 p) (Icc 0 F.L) x * (2 * Real.sqrt (E0 F.L (F.G 0 p) x)) -
            (X - F.B 0 p x) * (((F.L - 2 * x) * F.G 0 p x + x * (F.L - x) * derivWithin (F.G 0 p) (Icc 0 F.L) x) /
              Real.sqrt (E0 F.L (F.G 0 p) x))) / (4 * E0 F.L (F.G 0 p) x))
          (Icc CL.c' (CL.c + CL.σ / 2)) x := by
      intro x hx
      have hx0L := hsub0L hx
      have hEx_pos : 0 < E0 F.L (F.G 0 p) x := lt_of_lt_of_le hcE_pos (hE_bd p hp x hx).1
      have hBd := ((hR2.2.1 p hp).of_le (by norm_num)).differentiableOn one_ne_zero x hx0L |>.hasDerivWithinAt.mono hsub0L
      have hGd := ((hR2.1.1 p hp).of_le (by norm_num)).differentiableOn one_ne_zero x hx0L |>.hasDerivWithinAt.mono hsub0L
      have hEd : HasDerivWithinAt (E0 F.L (F.G 0 p))
          ((F.L - 2 * x) * F.G 0 p x + x * (F.L - x) * derivWithin (F.G 0 p) (Icc 0 F.L) x)
          (Icc CL.c' (CL.c + CL.σ / 2)) x := by
        have h1 := ((hasDerivWithinAt_id x (Icc CL.c' (CL.c + CL.σ / 2))).mul
          ((hasDerivWithinAt_id x (Icc CL.c' (CL.c + CL.σ / 2))).const_sub F.L)).mul hGd
        refine h1.congr_deriv ?_; simp only [Pi.mul_apply, id_eq]; ring
      have hsq := ((Real.hasDerivAt_sqrt hEx_pos.ne').comp_hasDerivWithinAt x hEd).const_mul 2
      have hsq_ne : (2 * ((fun y => Real.sqrt y) ∘ E0 F.L (F.G 0 p)) x) ≠ 0 := by
        dsimp only [Function.comp_apply]; positivity
      have hdiv := (hBd.const_sub X).div hsq hsq_ne
      refine hdiv.congr_deriv ?_
      dsimp only [Function.comp_apply]
      field_simp [(Real.sqrt_pos.mpr hEx_pos).ne']
      rw [Real.sq_sqrt hEx_pos.le]
      ring
    have hθ_d : ∀ x ∈ Icc CL.c' (CL.c + CL.σ / 2),
        HasDerivWithinAt (fun y => Real.arccos ((X - F.B 0 p y) / (2 * Real.sqrt (E0 F.L (F.G 0 p) y))))
          (-(1 / Real.sqrt (1 - ((X - F.B 0 p x) / (2 * Real.sqrt (E0 F.L (F.G 0 p) x))) ^ 2)) *
            ((-derivWithin (F.B 0 p) (Icc 0 F.L) x * (2 * Real.sqrt (E0 F.L (F.G 0 p) x)) -
              (X - F.B 0 p x) * (((F.L - 2 * x) * F.G 0 p x + x * (F.L - x) * derivWithin (F.G 0 p) (Icc 0 F.L) x) /
                Real.sqrt (E0 F.L (F.G 0 p) x))) / (4 * E0 F.L (F.G 0 p) x)))
          (Icc CL.c' (CL.c + CL.σ / 2)) x := by
      intro x hx
      have h1m := hw_bd x hx
      have hne1 : (X - F.B 0 p x) / (2 * Real.sqrt (E0 F.L (F.G 0 p) x)) ≠ 1 := by
        intro heq; rw [heq, one_pow, sub_self] at h1m; linarith [div_pos hcT_pos (by positivity : (0 : ℝ) < 4 * ME)]
      have hnem1 : (X - F.B 0 p x) / (2 * Real.sqrt (E0 F.L (F.G 0 p) x)) ≠ -1 := by
        intro heq; rw [heq, neg_one_sq, sub_self] at h1m; linarith [div_pos hcT_pos (by positivity : (0 : ℝ) < 4 * ME)]
      have harc := (Real.hasDerivAt_arccos hnem1 hne1).comp_hasDerivWithinAt x (hw_lip x hx)
      exact harc.congr_deriv (by ring)
    have hθ_bd : ∀ x ∈ Icc CL.c' (CL.c + CL.σ / 2),
        ‖-(1 / Real.sqrt (1 - ((X - F.B 0 p x) / (2 * Real.sqrt (E0 F.L (F.G 0 p) x))) ^ 2)) *
          ((-derivWithin (F.B 0 p) (Icc 0 F.L) x * (2 * Real.sqrt (E0 F.L (F.G 0 p) x)) -
            (X - F.B 0 p x) * (((F.L - 2 * x) * F.G 0 p x + x * (F.L - x) * derivWithin (F.G 0 p) (Icc 0 F.L) x) /
              Real.sqrt (E0 F.L (F.G 0 p) x))) / (4 * E0 F.L (F.G 0 p) x))‖ ≤ Lθ := by
      intro x hx
      have hx0L := hsub0L hx
      have hEx := hE_bd p hp x hx
      have hEx_pos : 0 < E0 F.L (F.G 0 p) x := lt_of_lt_of_le hcE_pos hEx.1
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_div, abs_one, abs_of_nonneg (Real.sqrt_nonneg _),
        abs_div, abs_of_pos (by positivity : 0 < 4 * E0 F.L (F.G 0 p) x)]
      have hinv : 1 / Real.sqrt (1 - ((X - F.B 0 p x) / (2 * Real.sqrt (E0 F.L (F.G 0 p) x))) ^ 2) ≤
          2 * Real.sqrt ME / Real.sqrt cT := by
        have h1 := Real.sqrt_le_sqrt (hw_bd x hx)
        have hsq4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [Real.sqrt_div hcT_pos.le, Real.sqrt_mul (by norm_num), hsq4] at h1
        have hpos : 0 < Real.sqrt cT / (2 * Real.sqrt ME) := by positivity
        have h2 := one_div_le_one_div_of_le hpos h1
        rwa [one_div_div] at h2
      have hX_bd : |X| ≤ MX := by
        rw [abs_le]; constructor
        · linarith [hX.1, neg_abs_le Jlo, le_max_left |Jlo| |Jhi|]
        · linarith [hX.2, le_abs_self Jhi, le_max_right |Jlo| |Jhi|]
      have hB0_bd : |F.B 0 p x| ≤ max MB0 0 := by
        rw [← Real.norm_eq_abs]; exact (hMB0 (p, x) ⟨hp, hx0L⟩).trans (le_max_left _ _)
      have hB1_bd : |derivWithin (F.B 0 p) (Icc 0 F.L) x| ≤ max MB1 0 := by
        rw [← Real.norm_eq_abs]; exact (hMB1 (p, x) ⟨hp, hx0L⟩).trans (le_max_left _ _)
      have hG0_bd : |F.G 0 p x| ≤ max MG0 0 := by
        rw [← Real.norm_eq_abs]; exact (hMG0 (p, x) ⟨hp, hx0L⟩).trans (le_max_left _ _)
      have hG1_bd : |derivWithin (F.G 0 p) (Icc 0 F.L) x| ≤ max MG1 0 := by
        rw [← Real.norm_eq_abs]; exact (hMG1 (p, x) ⟨hp, hx0L⟩).trans (le_max_left _ _)
      have hE1_bd : |(F.L - 2 * x) * F.G 0 p x + x * (F.L - x) * derivWithin (F.G 0 p) (Icc 0 F.L) x| ≤
          F.L * max MG0 0 + F.L ^ 2 * max MG1 0 := by
        have h1 : |F.L - 2 * x| ≤ F.L := by rw [abs_le]; constructor <;> linarith [hx0L.1, hx0L.2]
        have h2 : |x * (F.L - x)| ≤ F.L ^ 2 := by rw [abs_of_nonneg (mul_nonneg hx0L.1 (by linarith [hx0L.2]))]; nlinarith [hx0L.1, hx0L.2]
        calc |_| ≤ |(F.L - 2 * x) * F.G 0 p x| + |x * (F.L - x) * derivWithin (F.G 0 p) (Icc 0 F.L) x| := abs_add_le _ _
          _ = |F.L - 2 * x| * |F.G 0 p x| + |x * (F.L - x)| * |derivWithin (F.G 0 p) (Icc 0 F.L) x| := by rw [abs_mul, abs_mul]
          _ ≤ F.L * max MG0 0 + F.L ^ 2 * max MG1 0 := add_le_add
                (mul_le_mul h1 hG0_bd (abs_nonneg _) F.L_pos.le) (mul_le_mul h2 hG1_bd (abs_nonneg _) (sq_nonneg _))
      have hnum_bd : |-derivWithin (F.B 0 p) (Icc 0 F.L) x * (2 * Real.sqrt (E0 F.L (F.G 0 p) x)) -
          (X - F.B 0 p x) * (((F.L - 2 * x) * F.G 0 p x + x * (F.L - x) * derivWithin (F.G 0 p) (Icc 0 F.L) x) /
            Real.sqrt (E0 F.L (F.G 0 p) x))| ≤ Mnum := by
        calc |_| ≤ |-derivWithin (F.B 0 p) (Icc 0 F.L) x * (2 * Real.sqrt (E0 F.L (F.G 0 p) x))| +
              |(X - F.B 0 p x) * (((F.L - 2 * x) * F.G 0 p x + x * (F.L - x) * derivWithin (F.G 0 p) (Icc 0 F.L) x) /
                Real.sqrt (E0 F.L (F.G 0 p) x))| := abs_sub _ _
          _ ≤ max MB1 0 * (2 * Real.sqrt ME) +
              (MX + max MB0 0) * ((F.L * max MG0 0 + F.L ^ 2 * max MG1 0) / Real.sqrt cE) := by
            refine add_le_add ?_ ?_
            · rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * Real.sqrt (E0 F.L (F.G 0 p) x))]
              exact mul_le_mul hB1_bd (by gcongr; exact hEx.2) (by positivity) (le_max_right _ _)
            · rw [abs_mul, abs_div, abs_of_pos (Real.sqrt_pos.mpr hEx_pos)]
              refine mul_le_mul ((abs_sub _ _).trans (add_le_add hX_bd hB0_bd))
                (div_le_div₀ hE1_nn hE1_bd (Real.sqrt_pos.mpr hcE_pos) (Real.sqrt_le_sqrt hEx.1))
                (by positivity) (add_nonneg hMX0 hMB0_nn)
      have hq_bd : |_| / (4 * E0 F.L (F.G 0 p) x) ≤ Lw :=
        div_le_div₀ (by positivity) hnum_bd (by positivity) (by linarith [hEx.1])
      calc 1 / Real.sqrt (1 - ((X - F.B 0 p x) / (2 * Real.sqrt (E0 F.L (F.G 0 p) x))) ^ 2) *
            (|_| / (4 * E0 F.L (F.G 0 p) x))
          ≤ (2 * Real.sqrt ME / Real.sqrt cT) * Lw := mul_le_mul hinv hq_bd (by positivity) (by positivity)
        _ = Lθ := by dsimp only [Lθ]; ring
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hθ_d hθ_bd (convex_Icc _ _) hu hv
    simpa only [Real.norm_eq_abs] using hmv
  obtain ⟨Lθ, hLθ0, hθlip⟩ := hθ_lip
  -- Combine everything into `BulkPhaseInputs.casoratian`
  set E : ℝ := max EL ER
  set Cr : ℝ := LT / cT
  have hME_pos : 0 < ME := lt_of_lt_of_le hcE_pos hcE_ME
  set c_sin : ℝ := Real.sqrt cT / (2 * Real.sqrt ME)
  have hc_sin_pos : 0 < c_sin := by positivity
  have hE0 : 0 ≤ E := le_trans hEL0 (le_max_left _ _)
  have hCr0 : 0 ≤ Cr := div_nonneg hLT0 hcT_pos.le
  set K1 : ℝ := casK E Cr * (1 + Ca) * (1 + Cr) / c_sin
  set K2 : ℝ := Ca * (1 + Cr) * (1 + Lθ / c_sin) + Cr * (1 + Lθ / c_sin) + Lθ / c_sin
  set h_min : ℝ := min (min (min h0L h0R) (min h0A 1)) (min (CL.σ / 2) (min (CR.c' / 2) (CR.σ / 2)))
  have hh_min_pos : 0 < h_min :=
    lt_min (lt_min (lt_min hh0L hh0R) (lt_min hh0A one_pos)) (lt_min (half_pos hσL) (lt_min (half_pos hc'R) (half_pos hσR)))
  obtain ⟨N0_nat, hN0_nat⟩ := exists_N_step_le F hh_min_pos
  refine ⟨K1 + K2, Real.sqrt (2 / Real.pi), (N0_nat : ℝ), by positivity, ?_⟩
  intro μ hμ t ht X hX N hN
  have hN_le : N0_nat ≤ N := by exact_mod_cast hN
  have hstep : F.step N ≤ h_min := hN0_nat N hN_le
  have hhpos : 0 < F.step N := FormalResearch.JB.stepSize_pos F.L_pos N
  have hhL : F.step N ≤ h0L := hstep.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hhR : F.step N ≤ h0R := hstep.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hhA : F.step N ≤ h0A := hstep.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hh1 : F.step N ≤ 1 := hstep.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  have hhσL : F.step N ≤ CL.σ / 2 := hstep.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hhσR : F.step N ≤ min (CR.c' / 2) (CR.σ / 2) := hstep.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hp : (μ, t) ∈ P := hP μ hμ t ht
  set h := F.step N
  set pre : ℝ := Real.sqrt (2 / Real.pi) * Real.sqrt h
  refine ⟨pre, le_rfl, fun n hn0 hnN huc' huc => ?_⟩
  -- Phase sum equals `actionS0 F (μ, t) X` for `M ≤ 1`
  have hsum_eq : ∑ j ∈ range (M + 1), h ^ j * Sigma μ j X t = actionS0 F (μ, t) X := by
    interval_cases M
    · simp only [zero_add, Finset.sum_range_one, pow_zero, one_mul]; exact hS0 μ hμ X hX t ht
    · rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, one_mul, pow_one,
        hS0 μ hμ X hX t ht, hS1 μ hμ X hX t ht, mul_zero, add_zero]
  rw [hsum_eq]
  rw [show h ^ (max M 1) = h by rw [hmax1, pow_one]]
  set u := uNode h n
  set u' := uNode h (n + 1)
  have hu' : u' = u + h := by unfold u' u uNode; push_cast; ring
  have hu_mem : u ∈ Icc CL.c' (CL.c + CL.σ / 2) := ⟨huc', by linarith⟩
  have hu'_mem : u' ∈ Icc CL.c' (CL.c + CL.σ / 2) := ⟨by linarith [huc', hhpos], by linarith [huc, hhσL]⟩
  have hLs : h * ((N : ℝ) + 1) = F.L := step_mul_succ F N
  have hum : ∀ r : ℤ, uNode ((mirrorFamily F).step N) ((N : ℤ) - r) = F.L - uNode h r := fun r => by
    show uNode h ((N : ℤ) - r) = _; unfold uNode; push_cast; linear_combination hLs
  -- Mirror `T` identity: `T_mirror(L - v) = T(v)`
  have hT_mir : ∀ v, Tfun (mirrorFamily F).L ((mirrorFamily F).G 0 (μ, t)) ((mirrorFamily F).B 0 (μ, t)) X (F.L - v) =
      Tfun F.L (F.G 0 (μ, t)) (F.B 0 (μ, t)) X v := fun v => by
    unfold Tfun E0 mirrorFamily; dsimp only; rw [sub_sub_cancel]; ring
  -- Left and right phases at `n` and `n + 1`
  have hminL_nn : 0 ≤ min (CL.c' / 2) (CL.σ / 2) := le_min (half_pos hc'L).le (half_pos hσL).le
  have hminR_nn : 0 ≤ min (CR.c' / 2) (CR.σ / 2) := le_min (half_pos hc'R).le (half_pos hσR).le
  rw [hcoup.2] at hminR_nn
  have hL0 := hphL (μ, t) hp X hX N hhL n hn0 (by change CL.c' - min (CL.c' / 2) (CL.σ / 2) ≤ u; linarith) hu_mem.2
  have hL1 := hphL (μ, t) hp X hX N hhL (n + 1) (by omega)
    (by change CL.c' - min (CL.c' / 2) (CL.σ / 2) ≤ u'; linarith [hu', huc', hhpos]) hu'_mem.2
  have hR0 := hphR (μ, t) hp X hX N hhR ((N : ℤ) - n) (by omega)
    (by rw [hum, hcoup.2]; change F.L - CL.c - min ((F.L - CL.c) / 2) (CR.σ / 2) ≤ F.L - u; linarith only [huc, hminR_nn])
    (by rw [hum, hcoup.1]; change F.L - u ≤ F.L - CL.c' + CR.σ / 2; linarith only [huc', hσR])
  have hhσR' : h ≤ min (CR.c' / 2) (CR.σ / 2) := hhσR
  rw [hcoup.2] at hhσR'
  have huc'u : u ≤ CL.c := huc
  have hR1 := hphR (μ, t) hp X hX N hhR ((N : ℤ) - (n + 1)) (by omega)
    (by rw [hum, hcoup.2]; change F.L - CL.c - min ((F.L - CL.c) / 2) (CR.σ / 2) ≤ F.L - u'; linarith only [hu', huc'u, hhσR'])
    (by rw [hum, hcoup.1]; change F.L - u' ≤ F.L - CL.c' + CR.σ / 2; linarith only [hu', huc', hhpos, hσR])
  -- Rewrite `CL.psiHatL` / `CR.psiHatL` to `weberChain.psiHat`
  have hpL_eq : ∀ k, CL.psiHatL (μ, t) X N k =
      (weberChain F CL.c (bulkWeberYExt F (μ, t) X) (bulkG0 F (μ, t) X) (weberPP F (μ, t) N) (weberQQ F (μ, t) N X) (μ, t) X N).psiHat h 1 k :=
    fun k => by unfold BulkWeberChart.psiHatL; rw [hchL]
  have hpR_eq : ∀ k, CR.psiHatL (μ, t) X N k =
      (weberChain (mirrorFamily F) CR.c (bulkWeberYExt (mirrorFamily F) (μ, t) X) (bulkG0 (mirrorFamily F) (μ, t) X)
        (weberPP (mirrorFamily F) (μ, t) N) (weberQQ (mirrorFamily F) (μ, t) N X) (μ, t) X N).psiHat h 1 k :=
    fun k => by unfold BulkWeberChart.psiHatL; rw [hchR]; rfl
  -- Mirror phase sum `Θ_L + Θ_R = S_0`
  obtain ⟨gstar, hHg⟩ := hH
  have hadd0 := thetaL_add_mirror F.L_pos (hHg (μ, t) hp) (hR2.1.1 (μ, t) hp) (hR2.2.1 (μ, t) hp) X (u := u)
    ⟨by linarith [hu_mem.1, hc'L], by linarith [hu_mem.2, hcσL, hσL]⟩
  have hadd1 := thetaL_add_mirror F.L_pos (hHg (μ, t) hp) (hR2.1.1 (μ, t) hp) (hR2.2.1 (μ, t) hp) X (u := u')
    ⟨by linarith [hu'_mem.1, hc'L], by linarith [hu'_mem.2, hcσL, hσL]⟩
  set Φ : ℝ := actionS0 F (μ, t) X / h - Real.pi / 2
  set αn : ℝ := thetaL F.L (F.G 0 (μ, t)) (F.B 0 (μ, t)) X u / h - Real.pi / 4
  set θb : ℝ := (thetaL F.L (F.G 0 (μ, t)) (F.B 0 (μ, t)) X u' - thetaL F.L (F.G 0 (μ, t)) (F.B 0 (μ, t)) X u) / h
  have hαn1 : thetaL F.L (F.G 0 (μ, t)) (F.B 0 (μ, t)) X u' / h - Real.pi / 4 = αn + θb := by
    dsimp only [αn, θb]; field_simp [hhpos.ne']; ring
  have hS0_eq : actionS0 F (μ, t) X = ∫ v in (0 : ℝ)..F.L, actInt F.L (F.G 0 (μ, t)) (F.B 0 (μ, t)) X v := rfl
  have hmir_ph0 : thetaL (mirrorFamily F).L ((mirrorFamily F).G 0 (μ, t)) ((mirrorFamily F).B 0 (μ, t)) X (F.L - u) / h - Real.pi / 4 = Φ - αn := by
    dsimp only [Φ, αn]; rw [hS0_eq]
    have : thetaL (mirrorFamily F).L ((mirrorFamily F).G 0 (μ, t)) ((mirrorFamily F).B 0 (μ, t)) X (F.L - u) =
        (∫ v in (0 : ℝ)..F.L, actInt F.L (F.G 0 (μ, t)) (F.B 0 (μ, t)) X v) - thetaL F.L (F.G 0 (μ, t)) (F.B 0 (μ, t)) X u :=
      eq_sub_of_add_eq' hadd0
    rw [this]; field_simp [hhpos.ne']; ring
  have hmir_ph1 : thetaL (mirrorFamily F).L ((mirrorFamily F).G 0 (μ, t)) ((mirrorFamily F).B 0 (μ, t)) X (F.L - u') / h - Real.pi / 4 = Φ - (αn + θb) := by
    rw [← hαn1]; dsimp only [Φ]; rw [hS0_eq]
    have : thetaL (mirrorFamily F).L ((mirrorFamily F).G 0 (μ, t)) ((mirrorFamily F).B 0 (μ, t)) X (F.L - u') =
        (∫ v in (0 : ℝ)..F.L, actInt F.L (F.G 0 (μ, t)) (F.B 0 (μ, t)) X v) - thetaL F.L (F.G 0 (μ, t)) (F.B 0 (μ, t)) X u' :=
      eq_sub_of_add_eq' hadd1
    rw [this]; field_simp [hhpos.ne']; ring
  set Tn := Tfun F.L (F.G 0 (μ, t)) (F.B 0 (μ, t)) X u
  set Tn' := Tfun F.L (F.G 0 (μ, t)) (F.B 0 (μ, t)) X u'
  have hTn_ge : cT ≤ Tn := hT_lb (μ, t) hp X hX u hu_mem
  have hTn'_ge : cT ≤ Tn' := hT_lb (μ, t) hp X hX u' hu'_mem
  have hTn_pos : 0 < Tn := lt_of_lt_of_le hcT_pos hTn_ge
  have hTn'_pos : 0 < Tn' := lt_of_lt_of_le hcT_pos hTn'_ge
  set ρ := ampT h Tn
  set ρ' := ampT h Tn'
  have hρ_pos : 0 < ρ := ampT_pos hhpos hTn_pos
  have hρ'_pos : 0 < ρ' := ampT_pos hhpos hTn'_pos
  -- Step bound `|ρ' - ρ| ≤ Cr * h * ρ` and `|ρ - ρ'| ≤ Cr * h * ρ'`
  have hTdiff : |Tn' - Tn| ≤ LT * h := by
    have := hT_lip (μ, t) hp X hX u hu_mem u' hu'_mem
    rwa [show u' - u = h by linarith, abs_of_pos hhpos] at this
  have hρ_step1 : |ρ' - ρ| ≤ Cr * h * ρ := ampT_step_bound hhpos hcT_pos hLT0 hTn_ge hTn'_ge hTdiff
  have hρ_step2 : |ρ - ρ'| ≤ Cr * h * ρ' :=
    ampT_step_bound hhpos hcT_pos hLT0 hTn'_ge hTn_ge (by rwa [abs_sub_comm])
  -- Apply `cas_pair`
  have hL0' : |CL.psiHatL (μ, t) X N n - ρ * Real.cos αn| ≤ E * h * ρ := by
    rw [hpL_eq]
    exact hL0.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hhpos.le) hρ_pos.le)
  have hL1' : |CL.psiHatL (μ, t) X N (n + 1) - ρ' * Real.cos (αn + θb)| ≤ E * h * ρ' := by
    rw [hpL_eq, ← hαn1]
    exact hL1.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hhpos.le) hρ'_pos.le)
  have hR0' : |CR.psiHatL (μ, t) X N ((N : ℤ) - n) - ρ * Real.cos (Φ - αn)| ≤ E * h * ρ := by
    rw [hpR_eq]
    have h1 := hR0.2
    rw [hum, hT_mir] at h1
    change |(weberChain (mirrorFamily F) CR.c (bulkWeberYExt (mirrorFamily F) (μ, t) X) (bulkG0 (mirrorFamily F) (μ, t) X)
        (weberPP (mirrorFamily F) (μ, t) N) (weberQQ (mirrorFamily F) (μ, t) N X) (μ, t) X N).psiHat h 1 ((N : ℤ) - n) -
        ρ * Real.cos (thetaL (mirrorFamily F).L ((mirrorFamily F).G 0 (μ, t)) ((mirrorFamily F).B 0 (μ, t)) X (F.L - u) / h - Real.pi / 4)|
      ≤ ER * h * ρ at h1
    rw [hmir_ph0] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hhpos.le) hρ_pos.le)
  have hR1' : |CR.psiHatL (μ, t) X N ((N : ℤ) - (n + 1)) - ρ' * Real.cos (Φ - (αn + θb))| ≤ E * h * ρ' := by
    rw [hpR_eq]
    have h1 := hR1.2
    rw [hum, hT_mir] at h1
    change |(weberChain (mirrorFamily F) CR.c (bulkWeberYExt (mirrorFamily F) (μ, t) X) (bulkG0 (mirrorFamily F) (μ, t) X)
        (weberPP (mirrorFamily F) (μ, t) N) (weberQQ (mirrorFamily F) (μ, t) N X) (μ, t) X N).psiHat h 1 ((N : ℤ) - (n + 1)) -
        ρ' * Real.cos (thetaL (mirrorFamily F).L ((mirrorFamily F).G 0 (μ, t)) ((mirrorFamily F).B 0 (μ, t)) X (F.L - u') / h - Real.pi / 4)|
      ≤ ER * h * ρ' at h1
    rw [hmir_ph1] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hhpos.le) hρ'_pos.le)
  have hcp := cas_pair hρ_pos hρ'_pos hρ_pos hρ'_pos hL0' hL1' hR0' hR1' hρ_step1 hρ_step2 hhpos hh1 hE0 hCr0
  -- Compare `θb` with `θ(u) = arccos((X - B_0(u)) / (2 √E_0(u)))`
  set En := E0 F.L (F.G 0 (μ, t)) u
  have hEn_bd := hE_bd (μ, t) hp u hu_mem
  have hEn_pos : 0 < En := lt_of_lt_of_le hcE_pos hEn_bd.1
  set θn : ℝ := Real.arccos ((X - F.B 0 (μ, t) u) / (2 * Real.sqrt En))
  have hsin_θn : Real.sin θn = Real.sqrt Tn / (2 * Real.sqrt En) := by
    rw [Real.sin_arccos]
    have heq : 1 - ((X - F.B 0 (μ, t) u) / (2 * Real.sqrt En)) ^ 2 = Tn / (4 * En) := by
      rw [div_pow, mul_pow, Real.sq_sqrt hEn_pos.le]; unfold Tn Tfun; field_simp; ring
    have hsq4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [heq, Real.sqrt_div hTn_pos.le, Real.sqrt_mul (by norm_num), hsq4]
  have hsin_lb : c_sin ≤ Real.sin θn := by
    rw [hsin_θn]
    exact div_le_div₀ (by positivity) (Real.sqrt_le_sqrt hTn_ge) (by positivity) (by gcongr; exact hEn_bd.2)
  have hθb_diff : |θb - θn| ≤ Lθ * h := by
    set fθ : ℝ → ℝ := fun v => Real.arccos ((X - F.B 0 (μ, t) v) / (2 * Real.sqrt (E0 F.L (F.G 0 (μ, t)) v)))
    have hfθ_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b < F.L → IntervalIntegrable fθ MeasureTheory.volume a b := by
      intro a b ha hab hb
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      have hmeas : MeasureTheory.AEStronglyMeasurable fθ (MeasureTheory.volume.restrict (Ioc a b)) := by
        have hcont_oo : ContinuousOn fθ (Ioo 0 F.L) := by
          have hB_c : ContinuousOn (F.B 0 (μ, t)) (Ioo 0 F.L) :=
            ((hR2.2.1 (μ, t) hp).continuousOn).mono Ioo_subset_Icc_self
          have hG_c : ContinuousOn (F.G 0 (μ, t)) (Ioo 0 F.L) :=
            ((hR2.1.1 (μ, t) hp).continuousOn).mono Ioo_subset_Icc_self
          have hE_c : ContinuousOn (E0 F.L (F.G 0 (μ, t))) (Ioo 0 F.L) :=
            ((continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).mul hG_c)
          have hden_ne : ∀ v ∈ Ioo 0 F.L, 2 * Real.sqrt (E0 F.L (F.G 0 (μ, t)) v) ≠ 0 := fun v hv => by
            have hGpos : 0 < F.G 0 (μ, t) v :=
              lt_of_lt_of_le (hHg (μ, t) hp).gstar_pos ((hHg (μ, t) hp).G0_lb v (Ioo_subset_Icc_self hv))
            have hEpos : 0 < E0 F.L (F.G 0 (μ, t)) v := mul_pos (mul_pos hv.1 (by linarith [hv.2])) hGpos
            positivity
          exact Real.continuous_arccos.comp_continuousOn
            ((continuousOn_const.sub hB_c).div (continuousOn_const.mul hE_c.sqrt) hden_ne)
        have hsub_oo : Ioc a b ⊆ Ioo 0 F.L := fun v hv => ⟨lt_of_le_of_lt ha hv.1, lt_of_le_of_lt hv.2 hb⟩
        exact (hcont_oo.mono hsub_oo).aestronglyMeasurable measurableSet_Ioc
      refine (MeasureTheory.integrableOn_const (C := Real.pi) (hs := by simp)).mono' hmeas ?_
      filter_upwards with v
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.arccos_nonneg _)]
      exact Real.arccos_le_pi _
    have hint_diff : thetaL F.L (F.G 0 (μ, t)) (F.B 0 (μ, t)) X u' - thetaL F.L (F.G 0 (μ, t)) (F.B 0 (μ, t)) X u =
        ∫ v in u..u', fθ v := by
      have hi1 := hfθ_int 0 u le_rfl (by linarith [hu_mem.1, hc'L]) (by linarith [hu_mem.2, hcσL, hσL])
      have hi2 := hfθ_int u u' (by linarith [hu_mem.1, hc'L]) (by linarith [hu', hhpos]) (by linarith [hu'_mem.2, hcσL, hσL])
      have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      change (∫ v in (0 : ℝ)..u', fθ v) - (∫ v in (0 : ℝ)..u, fθ v) = ∫ v in u..u', fθ v
      linarith
    have hconst : ∫ _ in u..u', θn = h * θn := by rw [intervalIntegral.integral_const, smul_eq_mul, show u' - u = h by linarith]
    have hi_uu' : IntervalIntegrable fθ MeasureTheory.volume u u' :=
      hfθ_int u u' (by linarith [hu_mem.1, hc'L]) (by linarith [hu', hhpos]) (by linarith [hu'_mem.2, hcσL, hσL])
    have hθ_int : |∫ v in u..u', (fθ v - θn)| ≤ Lθ * h ^ 2 := by
      have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := MeasureTheory.volume) (a := u) (b := u') (by linarith : u ≤ u')
        (f := fun v => fθ v - θn)
      have hi_abs : IntervalIntegrable (fun v => |fθ v - θn|) MeasureTheory.volume u u' :=
        (hi_uu'.sub intervalIntegrable_const).abs
      have hmono := intervalIntegral.integral_mono_on (by linarith : u ≤ u') hi_abs intervalIntegrable_const fun v hv => by
        have hv_mem : v ∈ Icc CL.c' (CL.c + CL.σ / 2) := ⟨by linarith [hv.1, hu_mem.1], by linarith [hv.2, hu'_mem.2]⟩
        have hl := hθlip (μ, t) hp X hX u hu_mem v hv_mem
        have hv_diff : |v - u| ≤ h := by rw [abs_of_nonneg (by linarith [hv.1])]; linarith [hv.2, hu']
        exact hl.trans (mul_le_mul_of_nonneg_left hv_diff hLθ0)
      rw [intervalIntegral.integral_const, smul_eq_mul, show u' - u = h by linarith] at hmono
      exact h1.trans (by linarith)
    have hsub : θb - θn = (∫ v in u..u', (fθ v - θn)) / h := by
      rw [intervalIntegral.integral_sub hi_uu' intervalIntegrable_const, hconst, ← hint_diff]
      dsimp only [θb]; field_simp [hhpos.ne']
    rw [hsub, abs_div, abs_of_pos hhpos, div_le_iff₀ hhpos]
    linarith [hθ_int]
  have hsin_diff : |Real.sin θb - Real.sin θn| ≤ Lθ * h :=
    (Real.abs_sin_sub_sin_le θb θn).trans hθb_diff
  -- Compare `a_n * ρ * ρ' * sin θb` with `pre = √En * ρ^2 * sin θn`
  have hpre_eq : Real.sqrt En * (ρ * ρ) * Real.sin θn = pre := by
    rw [hsin_θn]; exact ampT_sq_mul_sin hhpos hEn_pos hTn_pos
  set an : ℝ := F.bondA (μ, t) N n
  have han_approx : |an - Real.sqrt En| ≤ Ca * h * Real.sqrt En := hA_approx (μ, t) hp N hhA n hn0 hnN huc' huc
  have han_le : an ≤ (1 + Ca) * Real.sqrt En := by
    have h1 := (abs_le.mp han_approx).2
    have h2 : Ca * h * Real.sqrt En ≤ Ca * Real.sqrt En :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hCa0 hh1) (Real.sqrt_nonneg _)
    linarith only [h1, h2]
  have han_nn : 0 ≤ an := by
    unfold an SymbolFamily.bondA; split_ifs; exact Real.sqrt_nonneg _; exact le_rfl
  have hρ'_le : ρ' ≤ (1 + Cr) * ρ := by
    have h1 := (abs_le.mp hρ_step1).2
    have h2 : Cr * h * ρ ≤ Cr * ρ := by
      have : Cr * h ≤ Cr := mul_le_of_le_one_right hCr0 hh1
      exact mul_le_mul_of_nonneg_right this hρ_pos.le
    linarith only [h1, h2]
  have hsin_le : |Real.sin θb| ≤ (1 + Lθ / c_sin) * Real.sin θn := by
    have h1 : |Real.sin θb| ≤ Real.sin θn + Lθ * h := by
      have htri := abs_sub_abs_le_abs_sub (Real.sin θb) (Real.sin θn)
      rw [abs_of_pos (lt_of_lt_of_le hc_sin_pos hsin_lb)] at htri
      linarith only [htri, hsin_diff]
    have h2 : Lθ * h ≤ (Lθ / c_sin) * Real.sin θn := by
      have h3 : Lθ * h ≤ Lθ := mul_le_of_le_one_right hLθ0 hh1
      have h4 : 1 ≤ Real.sin θn / c_sin := (one_le_div hc_sin_pos).mpr hsin_lb
      calc Lθ * h ≤ Lθ := h3
        _ ≤ Lθ * (Real.sin θn / c_sin) := le_mul_of_one_le_right hLθ0 h4
        _ = (Lθ / c_sin) * Real.sin θn := by ring
    linarith only [h1, h2]
  -- Error 1: `an * |C_raw - ρ * ρ' * sin Φ * sin θb| ≤ K1 * h * pre`
  have herr1 : |an * (CL.psiHatL (μ, t) X N n * CR.psiHatL (μ, t) X N ((N : ℤ) - (n + 1)) -
        CL.psiHatL (μ, t) X N (n + 1) * CR.psiHatL (μ, t) X N ((N : ℤ) - n)) -
        an * ρ * ρ' * Real.sin θb * Real.sin Φ| ≤ K1 * h * pre := by
    have heq : an * (CL.psiHatL (μ, t) X N n * CR.psiHatL (μ, t) X N ((N : ℤ) - (n + 1)) -
          CL.psiHatL (μ, t) X N (n + 1) * CR.psiHatL (μ, t) X N ((N : ℤ) - n)) -
          an * ρ * ρ' * Real.sin θb * Real.sin Φ =
        an * ((CL.psiHatL (μ, t) X N n * CR.psiHatL (μ, t) X N ((N : ℤ) - (n + 1)) -
          CL.psiHatL (μ, t) X N (n + 1) * CR.psiHatL (μ, t) X N ((N : ℤ) - n)) -
          ρ * ρ' * (Real.sin Φ * Real.sin θb)) := by ring
    rw [heq, abs_mul, abs_of_nonneg han_nn]
    have hK0 : 0 ≤ casK E Cr := casK_nonneg hE0 hCr0
    have hprod_le : an * (ρ * ρ') ≤ (1 + Ca) * (1 + Cr) / c_sin * pre := by
      rw [← hpre_eq]
      have h1 : an * (ρ * ρ') ≤ ((1 + Ca) * Real.sqrt En) * (ρ * ((1 + Cr) * ρ)) :=
        mul_le_mul han_le (mul_le_mul_of_nonneg_left hρ'_le hρ_pos.le) (mul_pos hρ_pos hρ'_pos).le (by positivity)
      have h2 : 1 ≤ Real.sin θn / c_sin := (one_le_div hc_sin_pos).mpr hsin_lb
      calc an * (ρ * ρ') ≤ (1 + Ca) * (1 + Cr) * (Real.sqrt En * (ρ * ρ)) := by linarith
        _ ≤ (1 + Ca) * (1 + Cr) * (Real.sqrt En * (ρ * ρ)) * (Real.sin θn / c_sin) :=
            le_mul_of_one_le_right (by positivity) h2
        _ = (1 + Ca) * (1 + Cr) / c_sin * (Real.sqrt En * (ρ * ρ) * Real.sin θn) := by ring
    calc an * |_| ≤ an * (casK E Cr * h * (ρ * ρ')) := mul_le_mul_of_nonneg_left hcp han_nn
      _ = casK E Cr * h * (an * (ρ * ρ')) := by ring
      _ ≤ casK E Cr * h * ((1 + Ca) * (1 + Cr) / c_sin * pre) :=
          mul_le_mul_of_nonneg_left hprod_le (mul_nonneg hK0 hhpos.le)
      _ = K1 * h * pre := by dsimp only [K1]; ring
  -- Error 2: `|an * ρ * ρ' * sin θb - pre| ≤ K2 * h * pre`
  have herr2 : |an * ρ * ρ' * Real.sin θb - pre| ≤ K2 * h * pre := by
    rw [← hpre_eq]
    have hsplit : an * ρ * ρ' * Real.sin θb - Real.sqrt En * (ρ * ρ) * Real.sin θn =
        (an - Real.sqrt En) * ρ * ρ' * Real.sin θb +
        Real.sqrt En * ρ * (ρ' - ρ) * Real.sin θb +
        Real.sqrt En * (ρ * ρ) * (Real.sin θb - Real.sin θn) := by ring
    rw [hsplit]
    have t1 : |(an - Real.sqrt En) * ρ * ρ' * Real.sin θb| ≤
        Ca * (1 + Cr) * (1 + Lθ / c_sin) * h * (Real.sqrt En * (ρ * ρ) * Real.sin θn) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hρ_pos, abs_of_pos hρ'_pos]
      calc |an - Real.sqrt En| * ρ * ρ' * |Real.sin θb|
          ≤ (Ca * h * Real.sqrt En) * ρ * ((1 + Cr) * ρ) * ((1 + Lθ / c_sin) * Real.sin θn) := by
            gcongr
        _ = Ca * (1 + Cr) * (1 + Lθ / c_sin) * h * (Real.sqrt En * (ρ * ρ) * Real.sin θn) := by ring
    have t2 : |Real.sqrt En * ρ * (ρ' - ρ) * Real.sin θb| ≤
        Cr * (1 + Lθ / c_sin) * h * (Real.sqrt En * (ρ * ρ) * Real.sin θn) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.sqrt_pos.mpr hEn_pos), abs_of_pos hρ_pos]
      calc Real.sqrt En * ρ * |ρ' - ρ| * |Real.sin θb|
          ≤ Real.sqrt En * ρ * (Cr * h * ρ) * ((1 + Lθ / c_sin) * Real.sin θn) := by
            gcongr
        _ = Cr * (1 + Lθ / c_sin) * h * (Real.sqrt En * (ρ * ρ) * Real.sin θn) := by ring
    have t3 : |Real.sqrt En * (ρ * ρ) * (Real.sin θb - Real.sin θn)| ≤
        (Lθ / c_sin) * h * (Real.sqrt En * (ρ * ρ) * Real.sin θn) := by
      rw [abs_mul, abs_of_pos (mul_pos (Real.sqrt_pos.mpr hEn_pos) (mul_pos hρ_pos hρ_pos))]
      have h1 : Lθ * h ≤ (Lθ / c_sin) * h * Real.sin θn := by
        have h2 : 1 ≤ Real.sin θn / c_sin := (one_le_div hc_sin_pos).mpr hsin_lb
        calc Lθ * h ≤ Lθ * h * (Real.sin θn / c_sin) := le_mul_of_one_le_right (mul_nonneg hLθ0 hhpos.le) h2
          _ = (Lθ / c_sin) * h * Real.sin θn := by ring
      calc Real.sqrt En * (ρ * ρ) * |Real.sin θb - Real.sin θn|
          ≤ Real.sqrt En * (ρ * ρ) * (Lθ * h) := mul_le_mul_of_nonneg_left hsin_diff (by positivity)
        _ ≤ Real.sqrt En * (ρ * ρ) * ((Lθ / c_sin) * h * Real.sin θn) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (Lθ / c_sin) * h * (Real.sqrt En * (ρ * ρ) * Real.sin θn) := by ring
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans
      ((add_le_add (add_le_add t1 t2) t3).trans (le_of_eq (by dsimp only [K2]; ring))))
  -- Combine `herr1` and `herr2`
  have hcomb : an * (CL.psiHatL (μ, t) X N n * CR.psiHatL (μ, t) X N ((N : ℤ) - (n + 1)) -
        CL.psiHatL (μ, t) X N (n + 1) * CR.psiHatL (μ, t) X N ((N : ℤ) - n)) - pre * Real.sin Φ =
      (an * (CL.psiHatL (μ, t) X N n * CR.psiHatL (μ, t) X N ((N : ℤ) - (n + 1)) -
        CL.psiHatL (μ, t) X N (n + 1) * CR.psiHatL (μ, t) X N ((N : ℤ) - n)) -
        an * ρ * ρ' * Real.sin θb * Real.sin Φ) +
      (an * ρ * ρ' * Real.sin θb - pre) * Real.sin Φ := by ring
  rw [hcomb]
  calc |_| ≤ |_| + |(an * ρ * ρ' * Real.sin θb - pre) * Real.sin Φ| := abs_add_le _ _
    _ ≤ K1 * h * pre + |an * ρ * ρ' * Real.sin θb - pre| * 1 := by
        gcongr
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (Real.abs_sin_le_one Φ) (abs_nonneg _)
    _ ≤ K1 * h * pre + K2 * h * pre := by linarith
    _ = (K1 + K2) * h * pre := by ring

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.bulkPhase_casoratian_m1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremA.bulkPhase_casoratian_m1

end FormalResearch.JacobiEigenvectors.TheoremA

end
