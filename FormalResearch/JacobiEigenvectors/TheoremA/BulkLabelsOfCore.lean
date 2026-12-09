module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Assembly.Labels
public import FormalResearch.JacobiEigenvectors.TheoremA.BulkLabelsCount
public import FormalResearch.JacobiEigenvectors.TheoremA.GlobalCountCores
public import FormalResearch.JacobiEigenvectors.TheoremA.SpectrumRestrict
public import FormalResearch.JacobiEigenvectors.TheoremA.BulkLabelsYLip
public import FormalResearch.JacobiEigenvectors.TheoremB.ThbBulkLocal
public import FormalResearch.JacobiEigenvectors.TheoremB.MirrorHyp

/-!
# Paper J, Phase III P5b: `BulkWindowLabels` from the bulk chart cores (thm:A (i), "Location and labels"; `lem:smo-bulkphase` (2), (3))

Source: Paper J `thmA.tex`, proof of `thm:A (i)`, paragraph "Location and labels"; `app_thmA.tex`, `lem:smo-bulkphase` (2) (the order-1 Casoratian `a_n rho_L rho_R [sin theta sin(S_0/h - pi/2) + O(h)]`), (3) (windows, counting).

## What `BulkWindowLabels` needs, and from where

`BulkWindowLabels F K t0 Jlo Jhi` says that every eigenvalue `X_k` of the matrix at `t = h` in the block satisfies `|S_0(X_k) - pi h (k + 1/2)| <= C h^2`.  The existing proof (`bulkLabels_core`,
`Assembly/Labels.lean`) goes through `BulkPhaseInputs` (`Sigma_reg`: joint `C^3` of the frozen action through collisions, `Sigma_bdd`), which the cores do not give.  The paper's proof needs only the
Casoratian at order 1.  Here the chain is:

1. `bulk_phase_row_amp` (`BulkLabelsPhase.lean`), `exact_phase_row_amp` (`BulkLabelsRow.lean`): the exact edge solutions have the explicit amplitude `ampRow (AA(u_n)) n (Y(u_n)/(2 sqrt u_n))` and phase `Theta_L/h - pi/4`.
2. `chart_amp_step` (`BulkLabelsRow.lean`): `rho(u_{n+1}) = rho(u_n)(1 + O(h))`, from the **named hypothesis `BulkAmpReg`** (Lipschitz dependence of `AA` and of the Weber coordinate `Y` on the row, note G7).
3. `bulk_cas1` (`BulkLabelsCas.lean`): the order-1 Casoratian `BulkCas1`.
4. `bulk_zero_window_free`, `bulk_node_sign_free`, `bulk_count_free`, `bulk_slope_free` (`BulkLabelsCount.lean`): windows, node signs, count and slope, with no `Sigma`.
5. `bulkLabels_core_free` (here): the induction along the eigenvalues from the soft anchor (`labels_of_anchor`), as in `bulkLabels_core` but with `C1 = 0` in the slope.
6. `bulkWindowLabels_of_cores` (here): the standing assumptions at a smaller radius `t0'`, positive bonds, the zone of the last block, the soft labels, and `bulkWindowLabels_of_le`.

## Named hypotheses left

* The row regularity of the leading corrector of every bulk chart, left and right: either `BulkAmpReg` (`bulkWindowLabels_of_cores`; `|AA(u_{n+1}) - AA(u_n)| <= LA h` and the same for `Y`) or, with the Lipschitz bound
  of the coordinate `Y` derived (`bulk_Y_step`, `BulkLabelsYLip.lean`), the existing Theorem B input `BulkRowReg` (`bulkWindowLabels_of_cores_rowReg`; only its `AA` row-step clause is used).  Not a field of `BulkWeberCore`.
* `hJlt : D.Jlo < D.Jhi`: the bulk range is not a point (the cores only say `Jlo <= Jhi`).

## Differences from the paper

The paper's positive prefactor `a_n rho_L rho_R sin theta` is the explicit `pre` of `BulkCas1`; the window width `C h^2` and the slope without `t`-loss follow as in `bulkLabels_core`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.TheoremA

open Set Filter Topology Finset FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.Charts
  FormalResearch.JacobiEigenvectors.TheoremB

variable {Par : Type*} [TopologicalSpace Par]

/-- Row regularity restricts to a smaller parameter set. -/
lemma BulkAmpReg.restrictSub {F : SymbolFamily Par} {P P' : Set Par} {Jlo Jhi : ℝ} {m : ℕ} {C : BulkWeberChart F P Jlo Jhi m pcU pcV}
    (h : BulkAmpReg C) (hP : P' ⊆ P) : BulkAmpReg (C.restrictSub hP) := by
  obtain ⟨LA, LY, H⟩ := h
  exact ⟨LA, LY, fun μ hμ => H μ (hP hμ)⟩

/-- **`BulkWindowLabels` from the chart inputs, PI-free** (`bulkLabels_core` with `Sigma` replaced by the order-1 Casoratian): see the module docstring. -/
theorem bulkLabels_core_free {T : SymbolFamily Par} {K : Set Par} {Kidx : ℕ} {t0 : ℝ} {cPC CPC : ℝ}
    (CI : ChartInputs T K Kidx t0 1 (2 * Kidx) pcU pcV cPC CPC)
    (hreg : ∀ ν, BulkAmpReg (CI.bulkL ν) ∧ BulkAmpReg (CI.bulkR ν))
    (ht0 : 0 < t0)
    (hstd : ∃ r, StdAssump (frozenFamily T Kidx) (paramSet K t0) Kidx r)
    (hlab : SoftLabels T Kidx K 1 CI.softUpL)
    (hpos : ∃ h1 : ℝ, 0 < h1 ∧ ∀ μ ∈ K, ∀ N : ℕ, T.step N ≤ h1 → ∀ n : ℤ, 0 ≤ n → n < N → 0 < T.bondA μ N n)
    (hJlt : CI.Jlo < CI.Jhi)
    (hzone : ∃ e : ℝ, 0 < e ∧ ∀ μ ∈ K, ∀ t ∈ Icc (-t0) t0,
      (frozenFamily T Kidx).bandHi (μ, t) - CI.softUpL.δ0 + e ≤ CI.Jhi) :
    ∀ ν, BulkWindowLabels (frozenFamily T Kidx) K t0 (CI.lo ν) (CI.hi ν) := by
  obtain ⟨r, hr⟩ := hstd
  have hP : ∀ μ ∈ K, ∀ t ∈ Icc (-t0) t0, (μ, t) ∈ paramSet K t0 := fun μ hμ t ht => ⟨hμ, ht⟩
  have hP0 : ∀ μ ∈ K, (μ, (0 : ℝ)) ∈ paramSet K t0 := fun μ hμ => ⟨hμ, ⟨by linarith, ht0.le⟩⟩
  -- the global statement, uniform over the blocks
  have hband : ∀ p ∈ paramSet K t0, (frozenFamily T Kidx).bandLo p < CI.Jlo ∧ CI.Jhi < (frozenFamily T Kidx).bandHi p :=
    fun p hp => let h := CI.cover p hp; ⟨h.1, h.2.2.1⟩
  obtain ⟨Lam, hLam, hlip⟩ := actionS0_lip_on hr hband
  have hcont : ∀ ν, ∀ μ ∈ K, ∀ t ∈ Icc (-t0) t0,
      ContinuousOn (fun X => actionS0 (frozenFamily T Kidx) (μ, t) X) (Icc (CI.lo ν) (CI.hi ν)) := by
    intro ν μ hμ t ht
    have hsub : Icc (CI.lo ν) (CI.hi ν) ⊆ Icc CI.Jlo CI.Jhi :=
      Icc_subset_Icc (CI.blocks_in_J ν).1 (CI.blocks_in_J ν).2.2
    have hLw : LipschitzOnWith (Real.toNNReal Lam) (fun X => actionS0 (frozenFamily T Kidx) (μ, t) X) (Icc (CI.lo ν) (CI.hi ν)) := by
      refine LipschitzOnWith.of_dist_le_mul (fun x hx y hy => ?_)
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hLam.le]
      exact hlip (μ, t) (hP μ hμ t ht) x (hsub hx) y (hsub hy)
    exact hLw.continuousOn
  have hcas := fun ν => bulk_cas1 (le_refl 1) CI.pc hP (CI.overlap_match ν) hr (hreg ν).1 (hreg ν).2
  have hcnt := fun ν => bulk_count_free (hcas ν) CI.pc hP (hcont ν) (CI.overlap_match ν) hr
  choose C h0 hC hh0 N1 hN1 hbc using hcnt
  have G : ∃ η : ℝ, 0 < η ∧ ∀ μ ∈ K, ∀ N : ℕ, (frozenFamily T Kidx).step N ≤ η → (frozenFamily T Kidx).step N ≤ t0 →
      ∀ (Xs : Fin (N + 1) → ℝ) (Um : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ),
        IsEigenSystem ((frozenFamily T Kidx).jacobiMat (μ, (frozenFamily T Kidx).step N) N) Xs Um →
        ∀ k : Fin (N + 1), ∀ ν, Xs k ∈ Icc (CI.lo ν) (CI.hi ν) →
          |actionS0 (frozenFamily T Kidx) (μ, (frozenFamily T Kidx).step N) (Xs k)
            - Real.pi * (frozenFamily T Kidx).step N * (((k : ℕ) : ℝ) + 1 / 2)| ≤ C ν * (frozenFamily T Kidx).step N ^ 2 := by
    by_cases hKne : K.Nonempty
    swap
    · exact ⟨1, one_pos, fun μ hμ => absurd ⟨μ, hμ⟩ hKne⟩
    obtain ⟨μ0, hμ0⟩ := hKne
    have hJ : CI.Jlo ≤ CI.Jhi := (CI.cover (μ0, 0) (hP0 μ0 hμ0)).2.1
    have hq := fun ν => bulk_slope_free (CI.bulkL ν) hr
    choose c hc hqs using hq
    obtain ⟨c', hc', hcc'⟩ := exists_unif_pos c hc
    set C1' : ℝ := 0 with hC1'
    obtain ⟨δ, hδ, hleb⟩ := leb_blocks CI.lo CI.hi CI.Jlo CI.Jhi CI.cover_bulk CI.blocks_in_J
    obtain ⟨ν1, -, -, hlo1, hν1⟩ := CI.cover_bulk CI.Jhi hJ le_rfl
    have hνtop : CI.hi ν1 = CI.Jhi := by
      rcases hν1 with h | h
      · exact absurd h (not_lt.mpr (CI.blocks_in_J ν1).2.2)
      · exact h
    have hνlt : CI.lo ν1 < CI.Jhi := by
      rcases hlo1 with h | h
      · exact h
      · rw [h]; exact hJlt
    obtain ⟨e, he, hze⟩ := hzone
    obtain ⟨Cs, h0s, hh0s, hsoft⟩ := soft_anchor_window CI (M' := 1) le_rfl hlab
    obtain ⟨h1p, hh1p, hposT⟩ := hpos
    have hpi := Real.pi_pos
    have hC1'0 : 0 ≤ C1' := le_rfl
    have hev : ∀ᶠ h in nhds (0 : ℝ), h < 1 ∧ h < h1p ∧ h < h0s ∧ Cs * h < Real.pi / 8 ∧ (Real.pi + C1') * h < c' * (δ / 2) ∧
        (2 * Real.pi + C1') * h < c' * min (CI.Jhi - CI.lo ν1) e ∧
        ∀ ν, (h < h0 ν ∧ h < T.L / ((N1 ν : ℝ) + 1) ∧ C ν * h < Real.pi / 8) := by
      filter_upwards [ev_mul_lt 1 one_pos, ev_mul_lt 1 hh1p, ev_mul_lt 1 hh0s, ev_mul_lt Cs (by positivity : 0 < Real.pi / 8),
        ev_mul_lt (Real.pi + C1') (by positivity : 0 < c' * (δ / 2)),
        ev_mul_lt (2 * Real.pi + C1') (mul_pos hc' (lt_min (sub_pos.mpr hνlt) he)),
        Filter.eventually_all.mpr (fun ν => (ev_mul_lt 1 (hh0 ν)).and ((ev_mul_lt 1 (div_pos T.L_pos (by positivity : (0 : ℝ) < (N1 ν : ℝ) + 1))).and
          (ev_mul_lt (C ν) (by positivity : 0 < Real.pi / 8))))] with h a1 a2 a3 a4 a5 a6 a7
      simp only [one_mul] at a1 a2 a3
      refine ⟨a1, a2, a3, a4, a5, a6, fun ν => ?_⟩
      obtain ⟨b1, b2, b3⟩ := a7 ν
      simp only [one_mul] at b1 b2
      exact ⟨b1, b2, b3⟩
    obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨ε / 2, by positivity, ?_⟩
    intro μ hμ N hN ht Xs Um hE k ν hk
    have hst : 0 < (frozenFamily T Kidx).step N := FormalResearch.JB.stepSize_pos T.L_pos N
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hεs (y := (frozenFamily T Kidx).step N)
      (by rw [Real.dist_eq, sub_zero, abs_of_pos hst]; linarith)
    have ht' : (frozenFamily T Kidx).step N ∈ Icc (-t0) t0 := ⟨by linarith, ht⟩
    have hp : (μ, (frozenFamily T Kidx).step N) ∈ paramSet K t0 := hP μ hμ _ ht'
    have hNN : ∀ ν, N1 ν ≤ N := by
      intro ν
      by_contra hcon
      rw [not_le] at hcon
      have h1 : ((N : ℝ) + 1) < (N1 ν : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ hcon
      have h2 : T.L / ((N1 ν : ℝ) + 1) < T.L / ((N : ℝ) + 1) := div_lt_div_of_pos_left T.L_pos (by positivity) h1
      have h3 : (frozenFamily T Kidx).step N = T.L / ((N : ℝ) + 1) := rfl
      linarith [(a7 ν).2.1]
    have h1N : 1 ≤ N := (hN1 ν1).trans (hNN ν1)
    have hpos' : ∀ n : ℤ, 0 ≤ n → n < N → 0 < (frozenFamily T Kidx).bondA (μ, (frozenFamily T Kidx).step N) N n := by
      intro n hn1 hn2
      rw [show (frozenFamily T Kidx).step N = T.step N from rfl, frozen_bondA_at_step]
      exact hposT μ hμ N a2.le n hn1 hn2
    have hF : ScaleFacts (fun X => actionS0 (frozenFamily T Kidx) (μ, (frozenFamily T Kidx).step N) X) (Set.range Xs) CI.Jlo CI.Jhi
        CI.lo CI.hi ((frozenFamily T Kidx).step N) (fun ν => C ν * (frozenFamily T Kidx).step N ^ 2) c' C1' δ := by
      refine ⟨hst, hc', hδ, ?_, a5, ?_, ?_, ?_, CI.blocks_in_J, hleb, ?_, ?_, ?_, ?_⟩
      · intro ν
        have h3 := mul_le_mul_of_nonneg_right (a7 ν).2.2.le hst.le
        nlinarith
      · exact strictAntiOn_of_blocks hδ _ hleb (fun ν => bulk_actionS0_strictAnti (CI.bulkL ν) hP hr μ hμ _ ht')
      · exact continuousOn_of_blocks hδ _ hleb (fun ν => hcont ν μ hμ _ ht')
      · exact fun x _ => actionS0_nonneg _ _ x
      · intro ν x hx y hy hxy
        have h3 := hqs ν (μ, (frozenFamily T Kidx).step N) hp x hx y hy hxy
        have h4 := mul_le_mul_of_nonneg_right (hcc' ν) (sub_nonneg.2 hxy)
        show c' * (y - x) - C1' * (frozenFamily T Kidx).step N ≤ actionS0 _ _ x - actionS0 _ _ y
        rw [hC1', zero_mul, sub_zero]
        linarith
      · intro ν x hx hxν
        obtain ⟨i, rfl⟩ := hx
        exact (hbc ν μ hμ _ ht' N (hNN ν) (a7 ν).1.le hpos').1 (Xs i) hxν (casD_eig_zero hpos' h1N Xs Um hE i)
      · intro ν j x hx hxν x' hx' hx'ν hw hw'
        obtain ⟨i, rfl⟩ := hx
        obtain ⟨i', rfl⟩ := hx'
        exact (hbc ν μ hμ _ ht' N (hNN ν) (a7 ν).1.le hpos').2.1 j (Xs i) hxν (Xs i') hx'ν
          (casD_eig_zero hpos' h1N Xs Um hE i) (casD_eig_zero hpos' h1N Xs Um hE i') hw hw'
      · intro ν j hbr
        obtain ⟨X, hX, hD, hw⟩ := (hbc ν μ hμ _ ht' N (hNN ν) (a7 ν).1.le hpos').2.2 j hbr
        obtain ⟨i, hi⟩ := casD_zero_exists_eig hpos' h1N hD Xs Um hE
        exact ⟨X, ⟨i, hi⟩, hX, hw⟩
    -- the anchor
    have hbig : (2 * Real.pi + C1') * (frozenFamily T Kidx).step N ≤ c' * min (CI.Jhi - CI.lo ν1) e := a6.le
    obtain ⟨y, ⟨a, rfl⟩, hy1, hy2, hyB⟩ := hF.anchor_exists ν1 hνtop hνlt e he hbig
    have hE' : IsEigenSystem (T.jacobiMat μ N) Xs Um := by
      rw [← frozenFamily_jacobiMat_at_step T Kidx μ N]; exact hE
    have hbandlt : CI.Jhi < (frozenFamily T Kidx).bandHi (μ, (frozenFamily T Kidx).step N) := (CI.cover _ hp).2.2.1
    have hz := hze μ hμ _ ht'
    have hq1 : (frozenFamily T Kidx).bandHi (μ, (frozenFamily T Kidx).step N) - Xs a ≤ CI.softUpL.δ0 := by linarith
    have hq2 : Xs a ≤ (frozenFamily T Kidx).bandHi (μ, (frozenFamily T Kidx).step N) := by linarith
    have hsa := hsoft μ hμ N a3.le ht Xs Um hE' a hq1 hq2
    have hal : ScaleFacts.lab (fun X => actionS0 (frozenFamily T Kidx) (μ, (frozenFamily T Kidx).step N) X)
        ((frozenFamily T Kidx).step N) (Xs a) = (a : ℕ) := by
      unfold ScaleFacts.lab
      refine floor_lab_eq hF.pih_pos ?_
      have h3 : Cs * (frozenFamily T Kidx).step N ^ 2 ≤ Real.pi * (frozenFamily T Kidx).step N / 8 := by
        have := mul_le_mul_of_nonneg_right a4.le hst.le
        nlinarith
      exact hsa.trans h3
    have hkB : Xs k ∈ Icc CI.Jlo CI.Jhi := ⟨(CI.blocks_in_J ν).1.trans hk.1, hk.2.trans (CI.blocks_in_J ν).2.2⟩
    have hlk := labels_of_anchor Xs hE.anti hF a hyB hal k hkB
    have hw := hF.win_lab (x := Xs k) ⟨k, rfl⟩ hk
    rw [hlk] at hw
    exact hw
  intro ν0
  obtain ⟨η, hη, hG⟩ := G
  refine ⟨C ν0, η, hη, ?_⟩
  intro μ hμ t ht N hN htN Xs Um hE k hk
  subst htN
  exact hG μ hμ N hN ht.2 Xs Um hE k ν0 hk


/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.bulkLabels_core_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremA.bulkLabels_core_free


/-- **`BulkWindowLabels` from the bulk chart cores, general form** (the row regularity is supplied at every radius `t0' <= t0` carrying the standing assumptions): for the charts `ChartInputs.ofCore D` of the order-1 cores `D`, the standing hypotheses (`hK`, `hH`, `hD`), the
row regularity `BulkAmpReg` of the bulk charts and the nondegeneracy `D.Jlo < D.Jhi`, every bulk block carries the labelled quantisation `|S_0(X_k) - pi h (k + 1/2)| <= C h^2`.  No `BulkPhaseInputs`, `Sigma`, `Layer4Inputs`. -/
theorem bulkWindowLabels_of_cores_gen {F : SymbolFamily Par} {K : Set Par} {Kidx : ℕ} {t0 : ℝ}
    (D : ChartCores F K Kidx t0 1 (2 * Kidx)) (ht0 : 0 < t0)
    (hK : IsCompact K) (hH : HypOn F K) (hD : DM F K (2 * Kidx + 1))
    (hreg : ∀ t0' : ℝ, ∀ hle : t0' ≤ t0, (∃ r, StdAssump (frozenFamily F Kidx) (paramSet K t0') Kidx r) →
      ∀ ν, BulkAmpReg (((ChartInputs.ofCore D).restrict hle).bulkL ν) ∧ BulkAmpReg (((ChartInputs.ofCore D).restrict hle).bulkR ν))
    (hJlt : D.Jlo < D.Jhi) :
    ∀ ν, BulkWindowLabels (frozenFamily F Kidx) K t0 ((ChartInputs.ofCore D).lo ν) ((ChartInputs.ofCore D).hi ν) := by
  classical
  set CI := ChartInputs.ofCore D with hCI
  obtain ⟨t1, ht1, r, hs1⟩ := HypMorse.frozenStandard F K Kidx hK hH hD
  set t0' : ℝ := min t0 (min t1 1) with ht0'def
  have ht0' : 0 < t0' := lt_min ht0 (lt_min ht1 one_pos)
  have hle : t0' ≤ t0 := min_le_left _ _
  have hle1 : t0' ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hle2 : t0' ≤ t1 := (min_le_right _ _).trans (min_le_left _ _)
  have hs' : StdAssump (frozenFamily F Kidx) (paramSet K t0') Kidx r :=
    stdAssump_restrict hs1 (paramSet_mono K hle2) (hK.prod isCompact_Icc)
  have hP : IsCompact (paramSet K t0') := hK.prod isCompact_Icc
  have hlab : SoftLabels F Kidx K 1 CI.softUpL := softLabels_of_chart (M := 1) (CI.restrict hle) ht0' le_rfl le_rfl ⟨r, hs'⟩
  -- positive bonds
  obtain ⟨C1, h1, hC1, hh1, hpos1⟩ := smoSM_of_DM F K (2 * Kidx + 1) hK hH hD
  have hpos : ∃ h1 : ℝ, 0 < h1 ∧ ∀ μ ∈ K, ∀ N : ℕ, F.step N ≤ h1 → ∀ n : ℤ, 0 ≤ n → n < N → 0 < F.bondA μ N n :=
    ⟨h1, hh1, fun μ hμ N hN n hn1 hn2 => ((hpos1 μ hμ N hN).1 n hn1 hn2).1⟩
  -- the zone of the last block
  have hR : CoreReg (frozenFamily F Kidx) (paramSet K 1) 2 :=
    coreReg_of_EK (hK.prod isCompact_Icc) (HypMorse.EK_frozen_of_reg 1 (HypMorse.frozenReg_of_dm hD))
  have hmono : paramSet K t0' ⊆ paramSet K 1 := paramSet_mono K hle1
  have hconHi : ContinuousOn (frozenFamily F Kidx).bandHi (paramSet K t0') :=
    (continuousOn_iff_continuous_domRestrict.mpr hR.contBandHi).mono hmono
  obtain ⟨eA, heA, hgA⟩ := exists_pos_lower_on hP (g := fun p => CI.Jhi + CI.softUpL.δ0 - (frozenFamily F Kidx).bandHi p)
    (continuousOn_const.add continuousOn_const |>.sub hconHi) (fun p hp => by
      have := (CI.cover p (paramSet_mono K hle hp)).2.2.2.1
      show 0 < CI.Jhi + CI.softUpL.δ0 - (frozenFamily F Kidx).bandHi p
      linarith)
  have hzone : ∃ e : ℝ, 0 < e ∧ ∀ μ ∈ K, ∀ t ∈ Icc (-t0') t0',
      (frozenFamily F Kidx).bandHi (μ, t) - CI.softUpL.δ0 + e ≤ CI.Jhi := by
    refine ⟨eA, heA, fun μ hμ t ht => ?_⟩
    have := hgA (μ, t) ⟨hμ, ht⟩
    linarith
  have hreg' := hreg t0' hle ⟨r, hs'⟩
  have hlabels' := bulkLabels_core_free (CI.restrict hle) hreg' ht0' ⟨r, hs'⟩ hlab hpos hJlt hzone
  exact fun ν => bulkWindowLabels_of_le hle ht0' (hlabels' ν)

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.bulkWindowLabels_of_cores_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremA.bulkWindowLabels_of_cores_gen

/-- **`BulkWindowLabels` from the bulk chart cores** (the premise `hbulk` of `eigGapBound_of_cores`), with the row regularity `BulkAmpReg` of the bulk charts as the named hypothesis. -/
theorem bulkWindowLabels_of_cores {F : SymbolFamily Par} {K : Set Par} {Kidx : ℕ} {t0 : ℝ}
    (D : ChartCores F K Kidx t0 1 (2 * Kidx)) (ht0 : 0 < t0)
    (hK : IsCompact K) (hH : HypOn F K) (hD : DM F K (2 * Kidx + 1))
    (hreg : ∀ ν, BulkAmpReg ((ChartInputs.ofCore D).bulkL ν) ∧ BulkAmpReg ((ChartInputs.ofCore D).bulkR ν))
    (hJlt : D.Jlo < D.Jhi) :
    ∀ ν, BulkWindowLabels (frozenFamily F Kidx) K t0 ((ChartInputs.ofCore D).lo ν) ((ChartInputs.ofCore D).hi ν) :=
  bulkWindowLabels_of_cores_gen D ht0 hK hH hD
    (fun _ hle _ ν => ⟨(hreg ν).1.restrictSub (paramSet_mono K hle), (hreg ν).2.restrictSub (paramSet_mono K hle)⟩) hJlt

/-- Row regularity from the `BulkRowReg` input of Theorem B (its `AA` row step) and the Lipschitz bound of the coordinate `Y` (`bulk_Y_step`). -/
lemma BulkAmpReg.of_rowReg {F : SymbolFamily (Par × ℝ)} {P : Set (Par × ℝ)} {Jlo Jhi : ℝ} {m : ℕ} {Kd r : ℕ}
    {C : BulkWeberChart F P Jlo Jhi m pcU pcV} (hrow : BulkRowReg C) (hr : StdAssump F P Kd r) : BulkAmpReg C := by
  obtain ⟨Cp, CA1, CPi, CD1, hCp, hCA1, hCPi, hCD1, hmain⟩ := hrow
  obtain ⟨LY, hLY0, hY⟩ := bulk_Y_step C hr
  refine ⟨CA1, LY, fun μ hμ X hX N hN n hn0 hn1 hov => ?_⟩
  have hst : 0 < F.step N := FormalResearch.JB.stepSize_pos F.L_pos N
  have hsucc : uNode (F.step N) (n + 1) = uNode (F.step N) n + F.step N := by
    unfold uNode; push_cast; ring
  obtain ⟨-, -, -, hNRc, -⟩ := C.shape μ hμ X hX N hN
  have hle : uNode (F.step N) (n + 1) ≤ C.c := le_trans (uNode_le_of_le hst.le hn1) hNRc
  refine ⟨(hmain μ hμ X hX N hN).2.1 n hn0 (by omega), ?_⟩
  have := hY μ hμ X hX (uNode (F.step N) n) (uNode (F.step N) (n + 1)) hov (by rw [hsucc]; linarith) hle
  rw [hsucc] at this ⊢
  have e : uNode (F.step N) n + F.step N - uNode (F.step N) n = F.step N := by ring
  rw [e] at this
  exact this

/-- `BulkRowReg` restricts to a smaller parameter set (every clause is for `p in P`). -/
lemma bulkRowReg_restrictSub {F : SymbolFamily (Par × ℝ)} {P P' : Set (Par × ℝ)} {Jlo Jhi : ℝ} {m : ℕ} {U V : ℝ → ℝ → ℝ}
    {C : BulkWeberChart F P Jlo Jhi m U V} (h : BulkRowReg C) (hP : P' ⊆ P) : BulkRowReg (C.restrictSub hP) := by
  obtain ⟨Cp, CA1, CPi, CD1, h1, h2, h3, h4, H⟩ := h
  exact ⟨Cp, CA1, CPi, CD1, h1, h2, h3, h4, fun p hp => H p (hP hp)⟩

/-- **`BulkWindowLabels` from the bulk chart cores, with the existing named input `BulkRowReg`** of Theorem B (the `AA` row step) in place of `BulkAmpReg`: the Lipschitz bound of the Weber coordinate is
derived (`bulk_Y_step`), so the only regularity premise is `BulkRowReg` of the left and right bulk charts (and `D.Jlo < D.Jhi`). -/
theorem bulkWindowLabels_of_cores_rowReg {F : SymbolFamily Par} {K : Set Par} {Kidx : ℕ} {t0 : ℝ}
    (D : ChartCores F K Kidx t0 1 (2 * Kidx)) (ht0 : 0 < t0)
    (hK : IsCompact K) (hH : HypOn F K) (hD : DM F K (2 * Kidx + 1))
    (hrow : ∀ ν, BulkRowReg ((ChartInputs.ofCore D).bulkL ν) ∧ BulkRowReg ((ChartInputs.ofCore D).bulkR ν))
    (hJlt : D.Jlo < D.Jhi) :
    ∀ ν, BulkWindowLabels (frozenFamily F Kidx) K t0 ((ChartInputs.ofCore D).lo ν) ((ChartInputs.ofCore D).hi ν) :=
  bulkWindowLabels_of_cores_gen D ht0 hK hH hD
    (fun t0' hle hstd ν => by
      obtain ⟨r, hr⟩ := hstd
      exact ⟨BulkAmpReg.of_rowReg (bulkRowReg_restrictSub (hrow ν).1 (paramSet_mono K hle)) hr,
        BulkAmpReg.of_rowReg (bulkRowReg_restrictSub (hrow ν).2 (paramSet_mono K hle)) (TheoremB.stdAssump_mirror hr)⟩) hJlt

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.bulkWindowLabels_of_cores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremA.bulkWindowLabels_of_cores


/-- **`EigGapBound` from the order-1 chart cores, with the bulk labels proved** (`eigGapBound_of_cores` with its premise `hbulk` discharged by `bulkWindowLabels_of_cores`): the remaining inputs are the row
regularity `BulkAmpReg` of the bulk charts and `D.Jlo < D.Jhi`. -/
theorem eigGapBound_of_cores_reg {F : SymbolFamily Par} {K : Set Par} {Kidx : ℕ} {t0 : ℝ}
    (D : ChartCores F K Kidx t0 1 (2 * Kidx)) (ht0 : 0 < t0)
    (hK : IsCompact K) (hH : HypOn F K) (hD : DM F K (2 * Kidx + 1))
    (hreg : ∀ ν, BulkAmpReg ((ChartInputs.ofCore D).bulkL ν) ∧ BulkAmpReg ((ChartInputs.ofCore D).bulkR ν))
    (hJlt : D.Jlo < D.Jhi) : EigGapBound F K :=
  eigGapBound_of_cores D ht0 hK hH hD (bulkWindowLabels_of_cores D ht0 hK hH hD hreg hJlt)

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.eigGapBound_of_cores_reg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremA.eigGapBound_of_cores_reg


/-- **`EigGapBound` from the order-1 chart cores** (`eigGapBound_of_cores` with `hbulk` discharged): the inputs are the standing hypotheses, `BulkRowReg` of the bulk charts (the row step of the leading corrector;
the input already used by Theorem B) and `D.Jlo < D.Jhi`. -/
theorem eigGapBound_of_cores_rowReg {F : SymbolFamily Par} {K : Set Par} {Kidx : ℕ} {t0 : ℝ}
    (D : ChartCores F K Kidx t0 1 (2 * Kidx)) (ht0 : 0 < t0)
    (hK : IsCompact K) (hH : HypOn F K) (hD : DM F K (2 * Kidx + 1))
    (hrow : ∀ ν, BulkRowReg ((ChartInputs.ofCore D).bulkL ν) ∧ BulkRowReg ((ChartInputs.ofCore D).bulkR ν))
    (hJlt : D.Jlo < D.Jhi) : EigGapBound F K :=
  eigGapBound_of_cores D ht0 hK hH hD (bulkWindowLabels_of_cores_rowReg D ht0 hK hH hD hrow hJlt)

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.bulkWindowLabels_of_cores_rowReg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremA.bulkWindowLabels_of_cores_rowReg

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.BulkAmpReg.of_rowReg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremA.BulkAmpReg.of_rowReg

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.eigGapBound_of_cores_rowReg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremA.eigGapBound_of_cores_rowReg

end FormalResearch.JacobiEigenvectors.TheoremA

end
