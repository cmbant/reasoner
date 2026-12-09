module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Assembly.M2ParamCalc
public import FormalResearch.JacobiEigenvectors.TheoremA.ActionDerivative
public import FormalResearch.JacobiEigenvectors.TheoremA.TruncationSM
public import FormalResearch.JacobiEigenvectors.Charts.ChartInputs

/-!
# Paper J, Milestone M2 (part 3b): `C^4` Turning Points Through Hard-Edge Collisions

Proves that for `Fz := frozenFamily (truncSM G 1) 1` on a compact parameter set `K'` and open
energy-freezing rectangle `U = (Jlo - ε, Jhi + ε) × (-t_big, t_big)` strictly inside the frozen
band:

* `(μ, p) ↦ Fz.uMinus (μ, p.2) p.1` and `(μ, p) ↦ Fz.uPlus (μ, p.2) p.1` are jointly continuous on
  `K' × U`;
* for each `μ ∈ K'`, `p ↦ Fz.uMinus (μ, p.2) p.1` and `p ↦ Fz.uPlus (μ, p.2) p.1` are `ContDiffOn ℝ 4`
  on `U` (even through hard-edge collisions `u_- = 0` or `u_+ = L`, via two-sided `C^4` Hestenes
  extension `hestenesBoth` and `contDiffAt_implicit_prod`);
* their `C^2` norms (`|u_±|`, `‖fderiv u_±‖`, `‖fderiv (fderiv u_±)‖`) are uniformly bounded over
  `μ ∈ K'` and `p ∈ Q := [Jlo, Jhi] × [-t0, t0] ⊆ U`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.TheoremA

open Set Filter Topology FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.Charts

variable {Par : Type*} [TopologicalSpace Par]

/-! ### Extended frozen discriminant `TeExt` -/

/-- Two-sided `C^4` Hestenes extension of the frozen discriminant `T^{(t)}(u; X)` of `truncSM G 1`. -/
def TeExt (G : SymbolFamily Par) (μ : Par) (p : ℝ × ℝ) (u : ℝ) : ℝ :=
  4 * (u * (G.L - u) * (hestenesBoth G.L (G.G 0 μ) u + p.2 * hestenesBoth G.L (G.G 1 μ) u)) -
    (p.1 - (hestenesBoth G.L (G.B 0 μ) u + p.2 * hestenesBoth G.L (G.B 1 μ) u)) ^ 2

omit [TopologicalSpace Par] in
lemma frozen_truncSM_G0 (G : SymbolFamily Par) (μ : Par) (t u : ℝ) :
    (frozenFamily (truncSM G 1) 1).G 0 (μ, t) u = G.G 0 μ u + t * G.G 1 μ u := by
  simp [frozenFamily, truncSM]

omit [TopologicalSpace Par] in
lemma frozen_truncSM_B0 (G : SymbolFamily Par) (μ : Par) (t u : ℝ) :
    (frozenFamily (truncSM G 1) 1).B 0 (μ, t) u = G.B 0 μ u + t * G.B 1 μ u := by
  simp [frozenFamily, truncSM]

omit [TopologicalSpace Par] in
lemma TeExt_eq_Tfun (G : SymbolFamily Par) (μ : Par) (p : ℝ × ℝ) {u : ℝ} (hu : u ∈ Icc 0 G.L) :
    TeExt G μ p u =
      Tfun (frozenFamily (truncSM G 1) 1).L ((frozenFamily (truncSM G 1) 1).G 0 (μ, p.2))
        ((frozenFamily (truncSM G 1) 1).B 0 (μ, p.2)) p.1 u := by
  unfold TeExt Tfun E0
  rw [hestenesBoth_eq_of_mem hu, hestenesBoth_eq_of_mem hu, hestenesBoth_eq_of_mem hu, hestenesBoth_eq_of_mem hu,
    frozen_truncSM_G0, frozen_truncSM_B0]
  rfl

lemma TeExt_contDiffOn {G : SymbolFamily Par} {K : Set Par} (hD : DM G K 1) {μ : Par} (hμ : μ ∈ K) :
    ContDiffOn ℝ 4 (fun q : (ℝ × ℝ) × ℝ => TeExt G μ q.1 q.2)
      (univ ×ˢ Ioo (-(G.L / 16)) (G.L + G.L / 16)) := by
  have hL : 0 < G.L := G.L_pos
  have hG0 : ContDiffOn ℝ 4 (hestenesBoth G.L (G.G 0 μ)) (Ioo (-(G.L / 16)) (G.L + G.L / 16)) :=
    (hestenesBoth_contDiffOn hL ((hD.reg 0 (Nat.zero_le 1)).1.1 μ hμ |>.of_le (by norm_num [regBudget]))).mono
      Ioo_subset_Icc_self
  have hB0 : ContDiffOn ℝ 4 (hestenesBoth G.L (G.B 0 μ)) (Ioo (-(G.L / 16)) (G.L + G.L / 16)) :=
    (hestenesBoth_contDiffOn hL ((hD.reg 0 (Nat.zero_le 1)).2.1 μ hμ |>.of_le (by norm_num [regBudget]))).mono
      Ioo_subset_Icc_self
  have hG1 : ContDiffOn ℝ 4 (hestenesBoth G.L (G.G 1 μ)) (Ioo (-(G.L / 16)) (G.L + G.L / 16)) :=
    (hestenesBoth_contDiffOn hL ((hD.reg 1 le_rfl).1.1 μ hμ |>.of_le (by norm_num [regBudget]))).mono
      Ioo_subset_Icc_self
  have hB1 : ContDiffOn ℝ 4 (hestenesBoth G.L (G.B 1 μ)) (Ioo (-(G.L / 16)) (G.L + G.L / 16)) :=
    (hestenesBoth_contDiffOn hL ((hD.reg 1 le_rfl).2.1 μ hμ |>.of_le (by norm_num [regBudget]))).mono
      Ioo_subset_Icc_self
  set S : Set ((ℝ × ℝ) × ℝ) := univ ×ˢ Ioo (-(G.L / 16)) (G.L + G.L / 16)
  have hG0c : ContDiffOn ℝ 4 (fun q : (ℝ × ℝ) × ℝ => hestenesBoth G.L (G.G 0 μ) q.2) S :=
    hG0.comp contDiff_snd.contDiffOn (fun q hq => hq.2)
  have hB0c : ContDiffOn ℝ 4 (fun q : (ℝ × ℝ) × ℝ => hestenesBoth G.L (G.B 0 μ) q.2) S :=
    hB0.comp contDiff_snd.contDiffOn (fun q hq => hq.2)
  have hG1c : ContDiffOn ℝ 4 (fun q : (ℝ × ℝ) × ℝ => hestenesBoth G.L (G.G 1 μ) q.2) S :=
    hG1.comp contDiff_snd.contDiffOn (fun q hq => hq.2)
  have hB1c : ContDiffOn ℝ 4 (fun q : (ℝ × ℝ) × ℝ => hestenesBoth G.L (G.B 1 μ) q.2) S :=
    hB1.comp contDiff_snd.contDiffOn (fun q hq => hq.2)
  have hu : ContDiffOn ℝ 4 (fun q : (ℝ × ℝ) × ℝ => q.2) S := contDiff_snd.contDiffOn
  have hX : ContDiffOn ℝ 4 (fun q : (ℝ × ℝ) × ℝ => q.1.1) S := (contDiff_fst.comp contDiff_fst).contDiffOn
  have ht : ContDiffOn ℝ 4 (fun q : (ℝ × ℝ) × ℝ => q.1.2) S := (contDiff_snd.comp contDiff_fst).contDiffOn
  exact (contDiffOn_const.mul ((hu.mul (contDiffOn_const.sub hu)).mul (hG0c.add (ht.mul hG1c)))).sub
    ((hX.sub (hB0c.add (ht.mul hB1c))).pow 2)

lemma frozen_principalReg2 {G : SymbolFamily Par} {K K' : Set Par}
    (hsub : K' ⊆ K) (hD : DM G K 1) {μ : Par} (hμ : μ ∈ K') (t : ℝ) :
    ContDiffOn ℝ 2 ((frozenFamily (truncSM G 1) 1).G 0 (μ, t)) (Icc 0 G.L) ∧
    ContDiffOn ℝ 2 ((frozenFamily (truncSM G 1) 1).B 0 (μ, t)) (Icc 0 G.L) := by
  have hG0 := ((hD.reg 0 (Nat.zero_le 1)).1.1 μ (hsub hμ)).of_le (by norm_num [regBudget] : (2 : WithTop ℕ∞) ≤ _)
  have hB0 := ((hD.reg 0 (Nat.zero_le 1)).2.1 μ (hsub hμ)).of_le (by norm_num [regBudget] : (2 : WithTop ℕ∞) ≤ _)
  have hG1 := ((hD.reg 1 le_rfl).1.1 μ (hsub hμ)).of_le (by norm_num [regBudget] : (2 : WithTop ℕ∞) ≤ _)
  have hB1 := ((hD.reg 1 le_rfl).2.1 μ (hsub hμ)).of_le (by norm_num [regBudget] : (2 : WithTop ℕ∞) ≤ _)
  exact ⟨(hG0.add (contDiffOn_const.mul hG1)).congr fun u _ => frozen_truncSM_G0 G μ t u,
    (hB0.add (contDiffOn_const.mul hB1)).congr fun u _ => frozen_truncSM_B0 G μ t u⟩

/-! ### Joint continuity of turning points `u_±(μ, X, t)` -/

/-- Joint continuity of `(μ, p) ↦ Fz.uMinus (μ, p.2) p.1` and `Fz.uPlus (μ, p.2) p.1` on `K' × U`. -/
lemma turning_continuousOn_frozen {G : SymbolFamily Par} {K K' : Set Par} {t_big Jlo Jhi ε : ℝ}
    (hsub : K' ⊆ K) (hD : DM G K 1)
    (hHfz : HypOn (frozenFamily (truncSM G 1) 1) (paramSet K' t_big))
    (hband : ∀ p ∈ paramSet K' t_big,
      (frozenFamily (truncSM G 1) 1).bandLo p < Jlo - ε ∧
      Jhi + ε < (frozenFamily (truncSM G 1) 1).bandHi p) :
    let Fz := frozenFamily (truncSM G 1) 1
    let U : Set (ℝ × ℝ) := Ioo (Jlo - ε) (Jhi + ε) ×ˢ Ioo (-t_big) t_big
    ContinuousOn (fun q : Par × (ℝ × ℝ) => Fz.uMinus (q.1, q.2.2) q.2.1) (K' ×ˢ U) ∧
    ContinuousOn (fun q : Par × (ℝ × ℝ) => Fz.uPlus (q.1, q.2.2) q.2.1) (K' ×ˢ U) := by
  intro Fz U
  obtain ⟨gstar, hHg⟩ := hHfz
  have hL : 0 < G.L := G.L_pos
  have hG0c : ContinuousOn (fun p : Par × ℝ => G.G 0 p.1 p.2) (K ×ˢ Icc 0 G.L) := by
    simpa only [iteratedDerivWithin_zero] using (hD.reg 0 (Nat.zero_le 1)).1.2 0 (Nat.zero_le _)
  have hB0c : ContinuousOn (fun p : Par × ℝ => G.B 0 p.1 p.2) (K ×ˢ Icc 0 G.L) := by
    simpa only [iteratedDerivWithin_zero] using (hD.reg 0 (Nat.zero_le 1)).2.2 0 (Nat.zero_le _)
  have hG1c : ContinuousOn (fun p : Par × ℝ => G.G 1 p.1 p.2) (K ×ˢ Icc 0 G.L) := by
    simpa only [iteratedDerivWithin_zero] using (hD.reg 1 le_rfl).1.2 0 (Nat.zero_le _)
  have hB1c : ContinuousOn (fun p : Par × ℝ => G.B 1 p.1 p.2) (K ×ˢ Icc 0 G.L) := by
    simpa only [iteratedDerivWithin_zero] using (hD.reg 1 le_rfl).2.2 0 (Nat.zero_le _)
  have hTc : ContinuousOn (fun q : (Par × (ℝ × ℝ)) × ℝ =>
      Tfun Fz.L (Fz.G 0 (q.1.1, q.1.2.2)) (Fz.B 0 (q.1.1, q.1.2.2)) q.1.2.1 q.2)
      ((K' ×ˢ U) ×ˢ Icc 0 G.L) := by
    set S := (K' ×ˢ U) ×ˢ Icc 0 G.L
    have h0 : ContinuousOn (fun q : (Par × (ℝ × ℝ)) × ℝ => G.G 0 q.1.1 q.2) S :=
      hG0c.comp (by fun_prop : ContinuousOn (fun q : (Par × (ℝ × ℝ)) × ℝ => (q.1.1, q.2)) S)
        fun q hq => ⟨hsub hq.1.1, hq.2⟩
    have h1 : ContinuousOn (fun q : (Par × (ℝ × ℝ)) × ℝ => G.G 1 q.1.1 q.2) S :=
      hG1c.comp (by fun_prop : ContinuousOn (fun q : (Par × (ℝ × ℝ)) × ℝ => (q.1.1, q.2)) S)
        fun q hq => ⟨hsub hq.1.1, hq.2⟩
    have h2 : ContinuousOn (fun q : (Par × (ℝ × ℝ)) × ℝ => G.B 0 q.1.1 q.2) S :=
      hB0c.comp (by fun_prop : ContinuousOn (fun q : (Par × (ℝ × ℝ)) × ℝ => (q.1.1, q.2)) S)
        fun q hq => ⟨hsub hq.1.1, hq.2⟩
    have h3 : ContinuousOn (fun q : (Par × (ℝ × ℝ)) × ℝ => G.B 1 q.1.1 q.2) S :=
      hB1c.comp (by fun_prop : ContinuousOn (fun q : (Par × (ℝ × ℝ)) × ℝ => (q.1.1, q.2)) S)
        fun q hq => ⟨hsub hq.1.1, hq.2⟩
    have h4 : ContinuousOn (fun q : (Par × (ℝ × ℝ)) × ℝ =>
        4 * (q.2 * (G.L - q.2) * (G.G 0 q.1.1 q.2 + q.1.2.2 * G.G 1 q.1.1 q.2)) -
          (q.1.2.1 - (G.B 0 q.1.1 q.2 + q.1.2.2 * G.B 1 q.1.1 q.2)) ^ 2) S := by
      have hu : ContinuousOn (fun q : (Par × (ℝ × ℝ)) × ℝ => q.2) S := by fun_prop
      have hX : ContinuousOn (fun q : (Par × (ℝ × ℝ)) × ℝ => q.1.2.1) S := by fun_prop
      have ht : ContinuousOn (fun q : (Par × (ℝ × ℝ)) × ℝ => q.1.2.2) S := by fun_prop
      exact (continuousOn_const.mul ((hu.mul (continuousOn_const.sub hu)).mul (h0.add (ht.mul h1)))).sub
        ((hX.sub (h2.add (ht.mul h3))).pow 2)
    exact h4.congr fun q _ => by unfold Tfun E0; rw [frozen_truncSM_G0, frozen_truncSM_B0]; rfl
  -- Helper: at any `q0 = (μ0, (X0, t0)) ∈ K' × U`, for every `δ > 0`, eventually `|a(q) - a(q0)| < δ` and `|b(q) - b(q0)| < δ`.
  have hbase : ∀ q ∈ K' ×ˢ U,
      0 ≤ Fz.uMinus (q.1, q.2.2) q.2.1 ∧ Fz.uMinus (q.1, q.2.2) q.2.1 < Fz.uPlus (q.1, q.2.2) q.2.1 ∧
      Fz.uPlus (q.1, q.2.2) q.2.1 ≤ G.L ∧
      (∀ u ∈ Icc 0 G.L, u ∉ Icc (Fz.uMinus (q.1, q.2.2) q.2.1) (Fz.uPlus (q.1, q.2.2) q.2.1) →
        Tfun Fz.L (Fz.G 0 (q.1, q.2.2)) (Fz.B 0 (q.1, q.2.2)) q.2.1 u < 0) ∧
      (∀ u ∈ Ioo (Fz.uMinus (q.1, q.2.2) q.2.1) (Fz.uPlus (q.1, q.2.2) q.2.1),
        0 < Tfun Fz.L (Fz.G 0 (q.1, q.2.2)) (Fz.B 0 (q.1, q.2.2)) q.2.1 u) := by
    intro q hq
    have hp : (q.1, q.2.2) ∈ paramSet K' t_big := ⟨hq.1, Ioo_subset_Icc_self hq.2.2⟩
    have hreg := frozen_principalReg2 hsub hD hq.1 q.2.2
    have hb := hband _ hp
    obtain ⟨a, b, ha, hab, hbL, ha_eq, hb_eq, -, -, hneg, hpos, -, -⟩ :=
      base_data hL (hHg _ hp) hreg.1 hreg.2 (lt_trans hb.1 hq.2.1.1) (lt_trans hq.2.1.2 hb.2)
    subst ha_eq; subst hb_eq
    exact ⟨ha, hab, hbL, hneg, hpos⟩
  -- Helper: tube lemma for strict negativity of `Tfun` on a compact subinterval `[c, d] ⊆ [0, L]`
  have htube : ∀ {q0 : Par × (ℝ × ℝ)} (_ : q0 ∈ K' ×ˢ U) {c d : ℝ},
      (∀ u ∈ Icc c d, u ∈ Icc 0 G.L ∧ Tfun Fz.L (Fz.G 0 (q0.1, q0.2.2)) (Fz.B 0 (q0.1, q0.2.2)) q0.2.1 u < 0) →
      ∀ᶠ q in 𝓝[K' ×ˢ U] q0,
        ∀ u ∈ Icc c d, Tfun Fz.L (Fz.G 0 (q.1, q.2.2)) (Fz.B 0 (q.1, q.2.2)) q.2.1 u < 0 := by
    intro q0 hq0 c d hcd
    have h1 : ∀ u ∈ Icc c d, ∃ W : Set (Par × (ℝ × ℝ)), IsOpen W ∧ q0 ∈ W ∧
        ∃ V : Set ℝ, IsOpen V ∧ u ∈ V ∧
        ∀ q ∈ W, q ∈ K' ×ˢ U → ∀ v ∈ V, v ∈ Icc 0 G.L →
          Tfun Fz.L (Fz.G 0 (q.1, q.2.2)) (Fz.B 0 (q.1, q.2.2)) q.2.1 v < 0 := by
      intro u hu
      have hptu := (hTc (q0, u) ⟨hq0, (hcd u hu).1⟩).eventually (eventually_lt_nhds (hcd u hu).2)
      rw [eventually_nhdsWithin_iff, nhds_prod_eq, Filter.eventually_prod_iff] at hptu
      obtain ⟨P1, hP1, P2, hP2, hP⟩ := hptu
      obtain ⟨W, hW_sub, hWo, hW0⟩ := mem_nhds_iff.mp hP1
      obtain ⟨V, hV_sub, hVo, hVu⟩ := mem_nhds_iff.mp hP2
      exact ⟨W, hWo, hW0, V, hVo, hVu, fun q hq hqK v hv hv0L => hP (hW_sub hq) (hV_sub hv) ⟨hqK, hv0L⟩⟩
    have h2 : ∀ u : ℝ, ∃ W : Set (Par × (ℝ × ℝ)), ∃ V : Set ℝ,
        u ∈ Icc c d → IsOpen W ∧ q0 ∈ W ∧ IsOpen V ∧ u ∈ V ∧
          ∀ q ∈ W, q ∈ K' ×ˢ U → ∀ v ∈ V, v ∈ Icc 0 G.L →
            Tfun Fz.L (Fz.G 0 (q.1, q.2.2)) (Fz.B 0 (q.1, q.2.2)) q.2.1 v < 0 := fun u => by
      by_cases hu : u ∈ Icc c d
      · obtain ⟨W, hWo, hW0, V, hVo, hVu, hWV⟩ := h1 u hu
        exact ⟨W, V, fun _ => ⟨hWo, hW0, hVo, hVu, hWV⟩⟩
      · exact ⟨univ, univ, fun h => (hu h).elim⟩
    choose W V hWV using h2
    obtain ⟨s, hs⟩ := (isCompact_Icc (a := c) (b := d)).elim_finite_subcover_image
      (fun u hu => (hWV u hu).2.2.1) (fun u hu => Set.mem_biUnion hu (hWV u hu).2.2.2.1)
    have hW_open : IsOpen (⋂ u ∈ s, W u) := hs.2.1.isOpen_biInter fun u hu => (hWV u (hs.1 hu)).1
    have hW_mem : q0 ∈ ⋂ u ∈ s, W u := Set.mem_iInter₂.mpr fun u hu => (hWV u (hs.1 hu)).2.1
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hW_open.mem_nhds hW_mem] with q hq hqK v hv
    obtain ⟨u, hus, hvV⟩ := Set.mem_iUnion₂.mp (hs.2.2 hv)
    exact (hWV u (hs.1 hus)).2.2.2.2 q (Set.mem_iInter₂.mp hq u hus) hqK v hvV (hcd v hv).1
  -- Continuity of `a` and `b` via compactness of `[0, a0 - δ]` / `[b0 + δ, L]` and positivity at `a0 + δ` / `b0 - δ`
  have hcont_both : ∀ q0 ∈ K' ×ˢ U, ∀ δ > 0,
      ∀ᶠ q in 𝓝[K' ×ˢ U] q0,
        |Fz.uMinus (q.1, q.2.2) q.2.1 - Fz.uMinus (q0.1, q0.2.2) q0.2.1| < δ ∧
        |Fz.uPlus (q.1, q.2.2) q.2.1 - Fz.uPlus (q0.1, q0.2.2) q0.2.1| < δ := by
    intro q0 hq0 δ hδ
    obtain ⟨ha0, hab0, hb0, hneg0, hpos0⟩ := hbase q0 hq0
    set a0 := Fz.uMinus (q0.1, q0.2.2) q0.2.1
    set b0 := Fz.uPlus (q0.1, q0.2.2) q0.2.1
    set δ' : ℝ := min (δ / 2) ((b0 - a0) / 4)
    have hδ' : 0 < δ' := lt_min (half_pos hδ) (by linarith)
    have hδ'_le : δ' ≤ (b0 - a0) / 4 := min_le_right _ _
    have hδ'_lt : δ' < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    -- Pointwise positivity at `u1 := a0 + δ'` and `u2 := b0 - δ'`
    have hu1_pos : ∀ᶠ q in 𝓝[K' ×ˢ U] q0,
        0 < Tfun Fz.L (Fz.G 0 (q.1, q.2.2)) (Fz.B 0 (q.1, q.2.2)) q.2.1 (a0 + δ') := by
      have hmem : a0 + δ' ∈ Icc 0 G.L := ⟨by linarith, by linarith⟩
      have hc := hTc.comp (continuousOn_id.prodMk continuousOn_const) fun q hq => ⟨hq, hmem⟩
      exact (hc q0 hq0).eventually (isOpen_lt continuous_const continuous_id |>.mem_nhds
        (hpos0 (a0 + δ') ⟨by linarith, by linarith⟩))
    have hu2_pos : ∀ᶠ q in 𝓝[K' ×ˢ U] q0,
        0 < Tfun Fz.L (Fz.G 0 (q.1, q.2.2)) (Fz.B 0 (q.1, q.2.2)) q.2.1 (b0 - δ') := by
      have hmem : b0 - δ' ∈ Icc 0 G.L := ⟨by linarith, by linarith⟩
      have hc := hTc.comp (continuousOn_id.prodMk continuousOn_const) fun q hq => ⟨hq, hmem⟩
      exact (hc q0 hq0).eventually (isOpen_lt continuous_const continuous_id |>.mem_nhds
        (hpos0 (b0 - δ') ⟨by linarith, by linarith⟩))
    have hleft_neg : ∀ᶠ q in 𝓝[K' ×ˢ U] q0,
        ∀ u ∈ Icc 0 (a0 - δ'), Tfun Fz.L (Fz.G 0 (q.1, q.2.2)) (Fz.B 0 (q.1, q.2.2)) q.2.1 u < 0 :=
      htube hq0 fun u hu => ⟨⟨hu.1, by linarith [hu.2]⟩, hneg0 u ⟨hu.1, by linarith [hu.2]⟩ (fun h => by linarith [h.1, hu.2])⟩
    have hright_neg : ∀ᶠ q in 𝓝[K' ×ˢ U] q0,
        ∀ u ∈ Icc (b0 + δ') G.L, Tfun Fz.L (Fz.G 0 (q.1, q.2.2)) (Fz.B 0 (q.1, q.2.2)) q.2.1 u < 0 :=
      htube hq0 fun u hu => ⟨⟨by linarith [hu.1], hu.2⟩, hneg0 u ⟨by linarith [hu.1], hu.2⟩ (fun h => by linarith [h.2, hu.1])⟩
    filter_upwards [self_mem_nhdsWithin, hu1_pos, hu2_pos, hleft_neg, hright_neg] with q hq h1 h2 hl hr
    obtain ⟨haq, habq, hbq, hnegq, -⟩ := hbase q hq
    -- `a(q) ≤ a0 + δ'` because `T(q, a0 + δ') > 0`
    have ha_le : Fz.uMinus (q.1, q.2.2) q.2.1 ≤ a0 + δ' := by
      by_contra hgt; push Not at hgt
      have := hnegq (a0 + δ') ⟨by linarith, by linarith⟩ (fun h => by linarith [h.1])
      linarith
    -- `a0 - δ' ≤ a(q)` because if `a(q) < a0 - δ'` then `a(q) ∈ [0, a0 - δ']` where `T < 0`, contradicting `T(a(q)) = 0`
    have ha_ge : a0 - δ' ≤ Fz.uMinus (q.1, q.2.2) q.2.1 := by
      by_contra hlt; push Not at hlt
      have hTn := hl (Fz.uMinus (q.1, q.2.2) q.2.1) ⟨haq, hlt.le⟩
      have hreg := frozen_principalReg2 hsub hD hq.1 q.2.2
      have hp : (q.1, q.2.2) ∈ paramSet K' t_big := ⟨hq.1, Ioo_subset_Icc_self hq.2.2⟩
      have hb := hband _ hp
      obtain ⟨a, b, -, -, -, ha_eq, -, hza, -, -, -, -, -⟩ :=
        base_data hL (hHg _ hp) hreg.1 hreg.2 (lt_trans hb.1 hq.2.1.1) (lt_trans hq.2.1.2 hb.2)
      rw [ha_eq] at hza; unfold Tfun at hTn; exact lt_irrefl 0 (hza.symm.trans_lt hTn)
    -- `b0 - δ' ≤ b(q)` because `T(q, b0 - δ') > 0`
    have hb_ge : b0 - δ' ≤ Fz.uPlus (q.1, q.2.2) q.2.1 := by
      by_contra hlt; push Not at hlt
      have := hnegq (b0 - δ') ⟨by linarith, by linarith⟩ (fun h => by linarith [h.2])
      linarith
    -- `b(q) ≤ b0 + δ'` because if `b0 + δ' < b(q)` then `b(q) ∈ [b0 + δ', L]` where `T < 0`
    have hb_le : Fz.uPlus (q.1, q.2.2) q.2.1 ≤ b0 + δ' := by
      by_contra hgt; push Not at hgt
      have hTn := hr (Fz.uPlus (q.1, q.2.2) q.2.1) ⟨hgt.le, hbq⟩
      have hreg := frozen_principalReg2 hsub hD hq.1 q.2.2
      have hp : (q.1, q.2.2) ∈ paramSet K' t_big := ⟨hq.1, Ioo_subset_Icc_self hq.2.2⟩
      have hb := hband _ hp
      obtain ⟨a, b, -, -, -, -, hb_eq, -, hzb, -, -, -, -⟩ :=
        base_data hL (hHg _ hp) hreg.1 hreg.2 (lt_trans hb.1 hq.2.1.1) (lt_trans hq.2.1.2 hb.2)
      rw [hb_eq] at hzb; unfold Tfun at hTn; exact lt_irrefl 0 (hzb.symm.trans_lt hTn)
    exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  constructor
  · intro q0 hq0
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro δ hδ
    filter_upwards [hcont_both q0 hq0 δ hδ] with q hq
    simpa only [Real.dist_eq] using hq.1
  · intro q0 hq0
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro δ hδ
    filter_upwards [hcont_both q0 hq0 δ hδ] with q hq
    simpa only [Real.dist_eq] using hq.2

/-! ### `C^4` regularity of `u_±(μ, X, t)` on `U` through hard-edge collisions -/

/-- For each `μ ∈ K'`, `p ↦ Fz.uMinus (μ, p.2) p.1` and `p ↦ Fz.uPlus (μ, p.2) p.1` are
`ContDiffOn ℝ 4` on the open rectangle `U = (Jlo - ε, Jhi + ε) × (-t_big, t_big)`. -/
theorem turning_contDiffOn_C4 {G : SymbolFamily Par} {K K' : Set Par} {t_big Jlo Jhi ε : ℝ}
    (hsub : K' ⊆ K) (hD : DM G K 1)
    (hHfz : HypOn (frozenFamily (truncSM G 1) 1) (paramSet K' t_big))
    (hband : ∀ p ∈ paramSet K' t_big,
      (frozenFamily (truncSM G 1) 1).bandLo p < Jlo - ε ∧
      Jhi + ε < (frozenFamily (truncSM G 1) 1).bandHi p)
    {μ : Par} (hμ : μ ∈ K') :
    let Fz := frozenFamily (truncSM G 1) 1
    let U : Set (ℝ × ℝ) := Ioo (Jlo - ε) (Jhi + ε) ×ˢ Ioo (-t_big) t_big
    ContDiffOn ℝ 4 (fun p : ℝ × ℝ => Fz.uMinus (μ, p.2) p.1) U ∧
    ContDiffOn ℝ 4 (fun p : ℝ × ℝ => Fz.uPlus (μ, p.2) p.1) U := by
  intro Fz U
  have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  obtain ⟨gstar, hHg⟩ := hHfz
  have hL : 0 < G.L := G.L_pos
  have hTe_cd := TeExt_contDiffOn hD (hsub hμ)
  obtain ⟨ha_c, hb_c⟩ := turning_continuousOn_frozen hsub hD ⟨gstar, hHg⟩ hband
  have hTe_open : IsOpen (univ ×ˢ Ioo (-(G.L / 16)) (G.L + G.L / 16) : Set ((ℝ × ℝ) × ℝ)) :=
    isOpen_univ.prod isOpen_Ioo
  have hderiv_eq : ∀ p ∈ U, ∀ u ∈ Icc 0 G.L,
      deriv (fun w => TeExt G μ p w) u =
        4 * E1G G.L (Fz.G 0 (μ, p.2)) u +
          2 * (p.1 - Fz.B 0 (μ, p.2) u) * derivWithin (Fz.B 0 (μ, p.2)) (Icc 0 G.L) u := by
    intro p _ u hu
    have hu_mem : (p, u) ∈ (univ : Set (ℝ × ℝ)) ×ˢ Ioo (-(G.L / 16)) (G.L + G.L / 16) :=
      ⟨trivial, ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩
    have hdiff : DifferentiableAt ℝ (fun w => TeExt G μ p w) u :=
      ((hTe_cd.contDiffAt (hTe_open.mem_nhds hu_mem)).differentiableAt (by norm_num)).comp u
        ((differentiableAt_const p).prodMk differentiableAt_id)
    have h1 := hdiff.hasDerivAt.hasDerivWithinAt (s := Icc 0 G.L)
    have h2 : HasDerivWithinAt (Tfun Fz.L (Fz.G 0 (μ, p.2)) (Fz.B 0 (μ, p.2)) p.1)
        (deriv (fun w => TeExt G μ p w) u) (Icc 0 G.L) u :=
      h1.congr (fun w hw => (TeExt_eq_Tfun G μ p hw).symm) (TeExt_eq_Tfun G μ p hu).symm
    have hreg := frozen_principalReg2 hsub hD hμ p.2
    have hGd := (hreg.1.of_le (by norm_num)).differentiableOn one_ne_zero u hu |>.hasDerivWithinAt
    have hBd := (hreg.2.of_le (by norm_num)).differentiableOn one_ne_zero u hu |>.hasDerivWithinAt
    have hE := (((hasDerivWithinAt_id u (Icc 0 G.L)).mul
      ((hasDerivWithinAt_id u (Icc 0 G.L)).const_sub G.L)).mul hGd).const_mul 4
    have hQ := (hBd.const_sub p.1).pow 2
    have h3 : HasDerivWithinAt (Tfun Fz.L (Fz.G 0 (μ, p.2)) (Fz.B 0 (μ, p.2)) p.1)
        (4 * E1G G.L (Fz.G 0 (μ, p.2)) u +
          2 * (p.1 - Fz.B 0 (μ, p.2) u) * derivWithin (Fz.B 0 (μ, p.2)) (Icc 0 G.L) u) (Icc 0 G.L) u := by
      refine (hE.sub hQ).congr_deriv ?_
      unfold E1G; simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.mul_apply, id_eq]; ring
    exact (h2.derivWithin (uniqueDiffOn_Icc hL u hu)).symm.trans (h3.derivWithin (uniqueDiffOn_Icc hL u hu))
  constructor
  · intro p0 hp0
    have hp_mem : (μ, p0.2) ∈ paramSet K' t_big := ⟨hμ, Ioo_subset_Icc_self hp0.2⟩
    have hreg := frozen_principalReg2 hsub hD hμ p0.2
    have hb := hband _ hp_mem
    obtain ⟨a0, b0, ha0, hab0, hb0, ha_eq, -, hza0, -, -, -, hda0, -⟩ :=
      base_data hL (hHg _ hp_mem) hreg.1 hreg.2 (lt_trans hb.1 hp0.1.1) (lt_trans hp0.1.2 hb.2)
    subst ha_eq
    have hmem0 : Fz.uMinus (μ, p0.2) p0.1 ∈ Icc 0 G.L := ⟨ha0, le_trans hab0.le hb0⟩
    have hF_at : ContDiffAt ℝ 4 (fun q : (ℝ × ℝ) × ℝ => TeExt G μ q.1 q.2) (p0, Fz.uMinus (μ, p0.2) p0.1) :=
      hTe_cd.contDiffAt (hTe_open.mem_nhds ⟨trivial, ⟨by linarith [hmem0.1], by linarith [hmem0.2]⟩⟩)
    have hη_c : ContinuousAt (fun p : ℝ × ℝ => Fz.uMinus (μ, p.2) p.1) p0 :=
      (ha_c.comp (continuousOn_const.prodMk continuousOn_id) fun p hp => ⟨hμ, hp⟩).continuousAt
        (hU_open.mem_nhds hp0)
    have hsol : ∀ᶠ p in 𝓝 p0, TeExt G μ p (Fz.uMinus (μ, p.2) p.1) = 0 := by
      filter_upwards [hU_open.mem_nhds hp0] with p hp
      have hp' : (μ, p.2) ∈ paramSet K' t_big := ⟨hμ, Ioo_subset_Icc_self hp.2⟩
      have hreg' := frozen_principalReg2 hsub hD hμ p.2
      have hb' := hband _ hp'
      obtain ⟨a, b, ha, hab, hbL, ha_e, -, hza, -, -, -, -, -⟩ :=
        base_data hL (hHg _ hp') hreg'.1 hreg'.2 (lt_trans hb'.1 hp.1.1) (lt_trans hp.1.2 hb'.2)
      subst ha_e
      have hmem : Fz.uMinus (μ, p.2) p.1 ∈ Icc 0 G.L := ⟨ha, le_trans hab.le hbL⟩
      rw [TeExt_eq_Tfun G μ p hmem]; exact hza
    have hFy : deriv (fun w => TeExt G μ p0 w) (Fz.uMinus (μ, p0.2) p0.1) ≠ 0 := by
      rw [hderiv_eq p0 hp0 (Fz.uMinus (μ, p0.2) p0.1) hmem0]
      exact hda0.ne'
    exact (contDiffAt_implicit_prod (n := 4) (by norm_num) hF_at rfl hη_c hsol hFy).contDiffWithinAt
  · intro p0 hp0
    have hp_mem : (μ, p0.2) ∈ paramSet K' t_big := ⟨hμ, Ioo_subset_Icc_self hp0.2⟩
    have hreg := frozen_principalReg2 hsub hD hμ p0.2
    have hb := hband _ hp_mem
    obtain ⟨a0, b0, ha0, hab0, hb0, -, hb_eq, -, hzb0, -, -, -, hdb0⟩ :=
      base_data hL (hHg _ hp_mem) hreg.1 hreg.2 (lt_trans hb.1 hp0.1.1) (lt_trans hp0.1.2 hb.2)
    subst hb_eq
    have hmem0 : Fz.uPlus (μ, p0.2) p0.1 ∈ Icc 0 G.L := ⟨le_trans ha0 hab0.le, hb0⟩
    have hF_at : ContDiffAt ℝ 4 (fun q : (ℝ × ℝ) × ℝ => TeExt G μ q.1 q.2) (p0, Fz.uPlus (μ, p0.2) p0.1) :=
      hTe_cd.contDiffAt (hTe_open.mem_nhds ⟨trivial, ⟨by linarith [hmem0.1], by linarith [hmem0.2]⟩⟩)
    have hη_c : ContinuousAt (fun p : ℝ × ℝ => Fz.uPlus (μ, p.2) p.1) p0 :=
      (hb_c.comp (continuousOn_const.prodMk continuousOn_id) fun p hp => ⟨hμ, hp⟩).continuousAt
        (hU_open.mem_nhds hp0)
    have hsol : ∀ᶠ p in 𝓝 p0, TeExt G μ p (Fz.uPlus (μ, p.2) p.1) = 0 := by
      filter_upwards [hU_open.mem_nhds hp0] with p hp
      have hp' : (μ, p.2) ∈ paramSet K' t_big := ⟨hμ, Ioo_subset_Icc_self hp.2⟩
      have hreg' := frozen_principalReg2 hsub hD hμ p.2
      have hb' := hband _ hp'
      obtain ⟨a, b, ha, hab, hbL, -, hb_e, -, hzb, -, -, -, -⟩ :=
        base_data hL (hHg _ hp') hreg'.1 hreg'.2 (lt_trans hb'.1 hp.1.1) (lt_trans hp.1.2 hb'.2)
      subst hb_e
      have hmem : Fz.uPlus (μ, p.2) p.1 ∈ Icc 0 G.L := ⟨le_trans ha hab.le, hbL⟩
      rw [TeExt_eq_Tfun G μ p hmem]; exact hzb
    have hFy : deriv (fun w => TeExt G μ p0 w) (Fz.uPlus (μ, p0.2) p0.1) ≠ 0 := by
      rw [hderiv_eq p0 hp0 (Fz.uPlus (μ, p0.2) p0.1) hmem0]
      exact hdb0.ne
    exact (contDiffAt_implicit_prod (n := 4) (by norm_num) hF_at rfl hη_c hsol hFy).contDiffWithinAt

end FormalResearch.JacobiEigenvectors.TheoremA

end
