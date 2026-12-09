module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Assembly.M2BulkActionBddData
public import FormalResearch.JacobiEigenvectors.TheoremA.SpectrumAssemblyBulk
public import FormalResearch.JacobiEigenvectors.TheoremA.StepZero

/-!
# Paper J, Milestone M2 (bulk action bound): enlarging the rectangle

Given `HypOn` of the frozen family and a strict band margin on `K' × [-t0, t0]` only, we produce
`t_big > t0` and `ε > 0` with the standing context `BCtx` on `K' × [-t_big, t_big]`:
* `hyp_enlarge`: `(H1)`--`(H3)` is uniformly open in `t` (`HypMorse.hyp_uniform` on `Par × ℝ`);
* `exists_ctx`: continuity of the band ends and a compactness argument give the uniform margin.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.TheoremA

open Set Filter Topology MeasureTheory FormalResearch.JacobiEigenvectors.Setting
  FormalResearch.JacobiEigenvectors.Charts

variable {Par : Type*} [TopologicalSpace Par]

/-- `HypOn` of the frozen family persists on a slightly larger `t`-interval. -/
lemma hyp_enlarge {G : SymbolFamily Par} {K K' : Set Par} {t0 : ℝ}
    (hK' : IsCompact K') (hsub : K' ⊆ K) (hD : DM G K 1) (ht0 : 0 < t0)
    (hH0 : HypOn (frozenFamily (truncSM G 1) 1) (paramSet K' t0)) :
    ∃ t2 : ℝ, t0 < t2 ∧ HypOn (frozenFamily (truncSM G 1) 1) (paramSet K' t2) := by
  set Fz := frozenFamily (truncSM G 1) 1 with hFz
  obtain ⟨g, hg⟩ := hH0
  have hE : EK Fz (paramSet K (|t0| + 1)) 1 (regBudget 1) :=
    HypMorse.EK_frozen_of_reg (|t0| + 1) (frozenReg_trunc G K 1 1 rfl hD)
  have hP : paramSet K' t0 ⊆ paramSet K (|t0| + 1) :=
    Set.prod_mono hsub (Icc_subset_Icc (by linarith [le_abs_self t0])
      (by linarith [le_abs_self t0]))
  have jG0 : JetReg (Fz.G 0) (paramSet K (|t0| + 1)) Fz.L 2 :=
    JetReg.mono (hE.reg 0 (Nat.zero_le _)).1 (by norm_num [regBudget])
  have jB0 : JetReg (Fz.B 0) (paramSet K (|t0| + 1)) Fz.L 2 :=
    JetReg.mono (hE.reg 0 (Nat.zero_le _)).2 (by norm_num [regBudget])
  have jG1 : JetReg (G.G 1) K Fz.L 2 :=
    JetReg.mono (hD.reg 1 le_rfl).1 (by norm_num [regBudget])
  have jB1 : JetReg (G.B 1) K Fz.L 2 :=
    JetReg.mono (hD.reg 1 le_rfl).2 (by norm_num [regBudget])
  have hKK : IsCompact (paramSet K' t0) := hK'.prod isCompact_Icc
  have hfst : ∀ ν ∈ paramSet K' t0, ν.1 ∈ K := fun ν hν => hsub hν.1
  have cG1 : ∀ i ≤ 2, ContinuousOn
      (fun p : (Par × ℝ) × ℝ => iteratedDerivWithin i (G.G 1 p.1.1) (Icc 0 Fz.L) p.2)
      (paramSet K' t0 ×ˢ Icc 0 Fz.L) := fun i hi =>
    (jG1.2 i hi).comp (f := fun p : (Par × ℝ) × ℝ => (p.1.1, p.2)) (by fun_prop)
      (fun z hz => ⟨hfst z.1 hz.1, hz.2⟩)
  have cB1 : ∀ i ≤ 2, ContinuousOn
      (fun p : (Par × ℝ) × ℝ => iteratedDerivWithin i (G.B 1 p.1.1) (Icc 0 Fz.L) p.2)
      (paramSet K' t0 ×ˢ Icc 0 Fz.L) := fun i hi =>
    (jB1.2 i hi).comp (f := fun p : (Par × ℝ) × ℝ => (p.1.1, p.2)) (by fun_prop)
      (fun z hz => ⟨hfst z.1 hz.1, hz.2⟩)
  obtain ⟨δ, hδ, hT⟩ := HypMorse.hyp_uniform (Par := Par × ℝ) (K := paramSet K' t0) (L := Fz.L)
    (g := g) Fz.L_pos hKK (fun ν => Fz.G 0 ν) (fun ν => G.G 1 ν.1) (fun ν => Fz.B 0 ν)
    (fun ν => G.B 1 ν.1)
    (fun ν hν => ⟨by exact_mod_cast jG0.1 ν (hP hν), by exact_mod_cast jG1.1 ν.1 (hfst ν hν),
      by exact_mod_cast jB0.1 ν (hP hν), by exact_mod_cast jB1.1 ν.1 (hfst ν hν)⟩)
    (fun i hi => ⟨(jG0.2 i hi).mono (Set.prod_mono hP subset_rfl), cG1 i hi,
      (jB0.2 i hi).mono (Set.prod_mono hP subset_rfl), cB1 i hi⟩)
    (fun ν hν => hg ν hν)
  refine ⟨t0 + δ / 2, by linarith, g / 2, ?_⟩
  rintro ⟨μ, τ⟩ ⟨hμ, hτ⟩
  set c : ℝ := max (-t0) (min τ t0) with hc
  have hct0 : -t0 ≤ c := le_max_left _ _
  have hct1 : c ≤ t0 := max_le (by linarith) (min_le_right _ _)
  have hν : (μ, c) ∈ paramSet K' t0 := ⟨hμ, hct0, hct1⟩
  have hlt : |τ - c| < δ := by
    rw [abs_lt]
    constructor <;> (simp only [hc, max_def, min_def]; split_ifs <;> linarith [hτ.1, hτ.2])
  have hT' := hT (τ - c) hlt (μ, c) hν
  have e1 : Fz.G 0 (μ, τ) = fun s => Fz.G 0 (μ, c) s + (τ - c) * G.G 1 μ s := by
    funext s
    show (frozenFamily (truncSM G 1) 1).G 0 (μ, τ) s = (frozenFamily (truncSM G 1) 1).G 0 (μ, c) s +
      (τ - c) * G.G 1 μ s
    rw [frozen_truncSM_G0, frozen_truncSM_G0]
    ring
  have e2 : Fz.B 0 (μ, τ) = fun s => Fz.B 0 (μ, c) s + (τ - c) * G.B 1 μ s := by
    funext s
    show (frozenFamily (truncSM G 1) 1).B 0 (μ, τ) s = (frozenFamily (truncSM G 1) 1).B 0 (μ, c) s +
      (τ - c) * G.B 1 μ s
    rw [frozen_truncSM_B0, frozen_truncSM_B0]
    ring
  rw [e1, e2]
  exact hT'

/-- The standing context on an enlarged rectangle: from `HypOn` and the band margin on
`K' × [-t0, t0]` alone, there are `t_big > t0` and `ε > 0` with `BCtx G K K' t_big Jlo Jhi ε`. -/
lemma exists_ctx {G : SymbolFamily Par} {K K' : Set Par} {t0 Jlo Jhi : ℝ}
    (hK : IsCompact K) (hK' : IsCompact K') (hsub : K' ⊆ K) (hD : DM G K 1) (ht0 : 0 < t0)
    (hH0 : HypOn (frozenFamily (truncSM G 1) 1) (paramSet K' t0))
    (hband0 : ∀ p ∈ paramSet K' t0,
      (frozenFamily (truncSM G 1) 1).bandLo p < Jlo ∧ Jhi < (frozenFamily (truncSM G 1) 1).bandHi p) :
    ∃ t_big ε : ℝ, t0 < t_big ∧ 0 < ε ∧ BCtx G K K' t_big Jlo Jhi ε := by
  set Fz := frozenFamily (truncSM G 1) 1 with hFz
  obtain ⟨t2, ht2, hH2⟩ := hyp_enlarge hK' hsub hD ht0 hH0
  have hR : CoreReg Fz (paramSet K t2) 2 :=
    coreReg_of_EK (hK.prod isCompact_Icc) (HypMorse.EK_frozen_of_reg t2 (frozenReg_trunc G K 1 1 rfl hD))
  have hmono : paramSet K' t2 ⊆ paramSet K t2 := Set.prod_mono hsub subset_rfl
  have hconHi : ContinuousOn Fz.bandHi (paramSet K' t2) :=
    (continuousOn_iff_continuous_domRestrict.mpr hR.contBandHi).mono hmono
  have hconLo : ContinuousOn Fz.bandLo (paramSet K' t2) := by
    have hNeg : ContinuousOn (fun p => -((negFamily Fz).bandHi p)) (paramSet K' t2) :=
      ((continuousOn_iff_continuous_domRestrict.mpr (hR.neg).contBandHi).mono hmono).neg
    refine hNeg.congr fun p _ => ?_
    dsimp only
    rw [negFamily_bandHi, neg_neg]
  set gap : Par × ℝ → ℝ := fun p => min (Jlo - Fz.bandLo p) (Fz.bandHi p - Jhi) with hgap
  have hgapc : ContinuousOn gap (paramSet K' t2) :=
    ContinuousOn.inf (continuousOn_const.sub hconLo) (hconHi.sub continuousOn_const)
  have hP0 : IsCompact (paramSet K' t0) := hK'.prod isCompact_Icc
  have hP2 : IsCompact (paramSet K' t2) := hK'.prod isCompact_Icc
  have hP02 : paramSet K' t0 ⊆ paramSet K' t2 :=
    Set.prod_mono subset_rfl (Icc_subset_Icc (by linarith) ht2.le)
  -- a positive margin `m` on `K' × [-t0, t0]`
  obtain ⟨m, hm, hmle⟩ : ∃ m : ℝ, 0 < m ∧ ∀ p ∈ paramSet K' t0, m ≤ gap p := by
    rcases (paramSet K' t0).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun p hp => by rw [he] at hp; exact absurd hp (Set.notMem_empty _)⟩
    obtain ⟨p0, hp0, hmin⟩ := hP0.exists_isMinOn hne (hgapc.mono hP02)
    exact ⟨gap p0, lt_min (sub_pos.mpr (hband0 p0 hp0).1) (sub_pos.mpr (hband0 p0 hp0).2),
      fun p hp => hmin hp⟩
  set ε : ℝ := m / 4 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  -- shrink `t2` to `t_big` keeping the margin `ε` on `K' × [-t_big, t_big]`
  obtain ⟨t_big, htb0, htb2, hgapb⟩ : ∃ t_big : ℝ, t0 < t_big ∧ t_big ≤ t2 ∧
      ∀ p ∈ paramSet K' t_big, ε < gap p := by
    have : CompactSpace (paramSet K' t2) := isCompact_iff_compactSpace.mp hP2
    have hgX : Continuous (fun x : paramSet K' t2 => gap x.1) :=
      continuousOn_iff_continuous_domRestrict.mp hgapc
    have hAc : IsCompact {x : paramSet K' t2 | gap x.1 ≤ ε} :=
      (isClosed_le hgX continuous_const).isCompact
    have hT : Continuous (fun x : paramSet K' t2 => |x.1.2|) :=
      continuous_abs.comp (continuous_snd.comp continuous_subtype_val)
    by_cases hne : {x : paramSet K' t2 | gap x.1 ≤ ε}.Nonempty
    · obtain ⟨x, hxA, hxmin⟩ := hAc.exists_isMinOn hne hT.continuousOn
      have hxt : t0 < |x.1.2| := by
        by_contra hcon
        have hx0 : x.1 ∈ paramSet K' t0 :=
          ⟨x.2.1, abs_le.mp (not_lt.mp hcon)⟩
        have := hmle x.1 hx0
        have hxA' : gap x.1 ≤ ε := hxA
        linarith
      refine ⟨min t2 ((t0 + |x.1.2|) / 2), lt_min ht2 (by linarith), min_le_left _ _, fun p hp => ?_⟩
      by_contra hcon
      have hpt : p.2 ∈ Icc (-t2) t2 := ⟨by linarith [hp.2.1, min_le_left t2 ((t0 + |x.1.2|) / 2)],
        by linarith [hp.2.2, min_le_left t2 ((t0 + |x.1.2|) / 2)]⟩
      have hpA : (⟨p, hp.1, hpt⟩ : paramSet K' t2) ∈ {x : paramSet K' t2 | gap x.1 ≤ ε} :=
        not_lt.mp hcon
      have h1 := hxmin hpA
      have h2 : |p.2| ≤ min t2 ((t0 + |x.1.2|) / 2) := abs_le.mpr hp.2
      have h3 := min_le_right t2 ((t0 + |x.1.2|) / 2)
      simp only [Set.mem_ofPred_eq] at h1
      linarith
    · refine ⟨t2, ht2, le_rfl, fun p hp => ?_⟩
      by_contra hcon
      exact hne ⟨⟨p, hp⟩, not_lt.mp hcon⟩
  have hPb : paramSet K' t_big ⊆ paramSet K' t2 :=
    Set.prod_mono subset_rfl (Icc_subset_Icc (by linarith) htb2)
  refine ⟨t_big, ε, htb0, hε0, ⟨hK', hsub, hD, ?_, fun p hp => ?_⟩⟩
  · obtain ⟨g2, hg2⟩ := hH2
    exact ⟨g2, fun p hp => hg2 p (hPb hp)⟩
  · have h := hgapb p hp
    have h1 := (lt_min_iff.mp h)
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.exists_ctx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_ctx

end FormalResearch.JacobiEigenvectors.TheoremA

end
