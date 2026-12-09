module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Assembly.M2BulkActionBddHad

/-!
# Paper J, Milestone M2 (bulk action bound): uniform jet bounds of the action-derivative integrands

For `μ` in a compact `K'` and `(p, s)` in `Q × [0, 1]` we bound uniformly the `C^2` jets of the two
integrands `PhiX`, `Phit` of `∂_X S_0` and `∂_t S_0` (after the substitution `u = a + (b - a) s` and
the Hadamard factorisation `T = s (1 - s) H`).  The inverse square root of `H` and the inverse of the
frozen discriminant weight stay in compact subsets of `(0, ∞)` by `hadamardH_lower` and `(H1)`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.TheoremA

open Set Filter Topology MeasureTheory FormalResearch.JacobiEigenvectors.Setting
  FormalResearch.JacobiEigenvectors.Charts

variable {Par : Type*} [TopologicalSpace Par]

omit [TopologicalSpace Par] in
/-- A uniform jet bound passes through a smooth function on `(0, ∞)` when the argument stays
uniformly above a positive constant. -/
lemma BJ.comp_pos {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Par → E → ℝ} {K : Set Par} {S : Set E} {c : ℝ} (hc : 0 < c)
    (hf : BJ n f K S) (hlow : ∀ μ ∈ K, ∀ x ∈ S, c ≤ f μ x) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ n g (Ioi 0)) : BJ n (fun μ x => g (f μ x)) K S := by
  obtain ⟨C, hC⟩ := hf.2
  have hb : ∀ μ ∈ K, ∀ x ∈ S, f μ x ≤ max C c := fun μ hμ x hx => by
    have h0 := hC μ hμ x hx 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero] at h0
    exact (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ h0).trans (le_max_left _ _))
  have hT := BJ.fixed (Par := Par) isOpen_Ioi hg (isCompact_Icc (a := c) (b := max C c))
    (fun y hy => lt_of_lt_of_le hc hy.1) K
  exact BJ.comp hT hf (fun μ hμ x hx => ⟨hlow μ hμ x hx, hb μ hμ x hx⟩)

/-- The substitution point `u = a + (b - a) s`, `q = (p, s)`. -/
def uT (G : SymbolFamily Par) (μ : Par) (q : (ℝ × ℝ) × ℝ) : ℝ :=
  aT G μ q.1 + (bT G μ q.1 - aT G μ q.1) * q.2

/-- `G_0 + t G_1` along the substitution (Hestenes extended). -/
def GtE (G : SymbolFamily Par) (μ : Par) (q : (ℝ × ℝ) × ℝ) : ℝ :=
  hestenesBoth G.L (G.G 0 μ) (uT G μ q) + q.1.2 * hestenesBoth G.L (G.G 1 μ) (uT G μ q)

/-- `B_0 + t B_1` along the substitution (Hestenes extended). -/
def BtE (G : SymbolFamily Par) (μ : Par) (q : (ℝ × ℝ) × ℝ) : ℝ :=
  hestenesBoth G.L (G.B 0 μ) (uT G μ q) + q.1.2 * hestenesBoth G.L (G.B 1 μ) (uT G μ q)

/-- The integrand of `∂_X S_0` (after substitution and Hadamard factorisation). -/
def PhiX (G : SymbolFamily Par) (μ : Par) (q : (ℝ × ℝ) × ℝ) : ℝ :=
  -(bT G μ q.1 - aT G μ q.1) / Real.sqrt (hadamardH G μ q.1 q.2)

/-- The integrand of `∂_t S_0` (after substitution and Hadamard factorisation). -/
def Phit (G : SymbolFamily Par) (μ : Par) (q : (ℝ × ℝ) × ℝ) : ℝ :=
  (bT G μ q.1 - aT G μ q.1) *
    (hestenesBoth G.L (G.B 1 μ) (uT G μ q) +
      (q.1.1 - BtE G μ q) * hestenesBoth G.L (G.G 1 μ) (uT G μ q) / (2 * GtE G μ q)) /
    Real.sqrt (hadamardH G μ q.1 q.2)

lemma uT_mem {G : SymbolFamily Par} {K K' : Set Par} {t_big Jlo Jhi ε : ℝ}
    (h : BCtx G K K' t_big Jlo Jhi ε) {μ : Par} (hμ : μ ∈ K') {q : (ℝ × ℝ) × ℝ}
    (hp : q.1 ∈ URect t_big Jlo Jhi ε) (hs : q.2 ∈ Icc (0 : ℝ) 1) :
    uT G μ q ∈ Icc 0 G.L := by
  obtain ⟨d1, d2, d3, -⟩ := root_data h hμ hp
  have hba : 0 ≤ bT G μ q.1 - aT G μ q.1 := by unfold aT bT; linarith
  have ha : 0 ≤ aT G μ q.1 := d1
  have hb : bT G μ q.1 ≤ G.L := d3
  unfold uT
  exact ⟨by nlinarith only [ha, hba, hs.1], by nlinarith only [hb, hba, hs.2]⟩

/-- `GtE` is the frozen `G_0` along the substitution, hence `≥ g_*`. -/
lemma GtE_lower {G : SymbolFamily Par} {K K' : Set Par} {t_big Jlo Jhi ε : ℝ}
    (h : BCtx G K K' t_big Jlo Jhi ε) :
    ∃ g : ℝ, 0 < g ∧ ∀ μ ∈ K', ∀ q : (ℝ × ℝ) × ℝ, q.1 ∈ URect t_big Jlo Jhi ε →
      q.2 ∈ Icc (0 : ℝ) 1 → g ≤ GtE G μ q := by
  obtain ⟨gstar, hHg⟩ := h.hH
  by_cases hg : 0 < gstar
  · refine ⟨gstar, hg, fun μ hμ q hq hs => ?_⟩
    have hμt : (μ, q.1.2) ∈ paramSet K' t_big := ⟨hμ, Ioo_subset_Icc_self hq.2⟩
    have hu := uT_mem h hμ hq hs
    have e : GtE G μ q = (frozenFamily (truncSM G 1) 1).G 0 (μ, q.1.2) (uT G μ q) := by
      unfold GtE
      rw [hestenesBoth_eq_of_mem hu, hestenesBoth_eq_of_mem hu, frozen_truncSM_G0]
    rw [e]
    exact (hHg _ hμt).G0_lb _ hu
  · exact ⟨1, one_pos, fun μ hμ q hq hs =>
      absurd (hHg (μ, q.1.2) ⟨hμ, Ioo_subset_Icc_self hq.2⟩).gstar_pos hg⟩

/-- Uniform `C^2` jet bounds of `PhiX` and `Phit` on `Q × [0, 1]`. -/
lemma bj_Phi {G : SymbolFamily Par} {K K' : Set Par} {t_big Jlo Jhi ε : ℝ}
    (h : BCtx G K K' t_big Jlo Jhi ε) {Q : Set (ℝ × ℝ)} (hQ : IsCompact Q)
    (hQU : Q ⊆ URect t_big Jlo Jhi ε) :
    BJ 2 (PhiX G) K' (Q ×ˢ Icc (0 : ℝ) 1) ∧ BJ 2 (Phit G) K' (Q ×ˢ Icc (0 : ℝ) 1) := by
  set S : Set ((ℝ × ℝ) × ℝ) := Q ×ˢ Icc (0 : ℝ) 1 with hS
  have hSc : IsCompact S := hQ.prod isCompact_Icc
  have fixedF : ∀ {g : (ℝ × ℝ) × ℝ → ℝ}, ContDiff ℝ 2 g → BJ 2 (fun (_ : Par) => g) K' S :=
    fun {g} hg => BJ.fixed isOpen_univ hg.contDiffOn hSc (subset_univ _) K'
  have hP1 : BJ 2 (fun (_ : Par) (q : (ℝ × ℝ) × ℝ) => q.1) K' S :=
    BJ.fixed isOpen_univ (by fun_prop : ContDiffOn ℝ 2 (fun q : (ℝ × ℝ) × ℝ => q.1) univ)
      hSc (subset_univ _) K'
  have hs : BJ 2 (fun (_ : Par) (q : (ℝ × ℝ) × ℝ) => q.2) K' S := fixedF (by fun_prop)
  have hX : BJ 2 (fun (_ : Par) (q : (ℝ × ℝ) × ℝ) => q.1.1) K' S := fixedF (by fun_prop)
  have ht : BJ 2 (fun (_ : Par) (q : (ℝ × ℝ) × ℝ) => q.1.2) K' S := fixedF (by fun_prop)
  have hmapP : ∀ μ ∈ K', ∀ q ∈ S, (fun q : (ℝ × ℝ) × ℝ => q.1) q ∈ Q := fun _ _ q hq => hq.1
  obtain ⟨hA, hB⟩ := bj_turning h hQ hQU
  have a5 : BJ 2 (fun μ (q : (ℝ × ℝ) × ℝ) => aT G μ q.1) K' S := BJ.comp hA hP1 hmapP
  have b5 : BJ 2 (fun μ (q : (ℝ × ℝ) × ℝ) => bT G μ q.1) K' S := BJ.comp hB hP1 hmapP
  have hu : BJ 2 (uT G) K' S := by
    have := a5.add ((b5.sub a5).mul hs)
    exact BJ.congr_fun (fun μ x => by simp only [uT]) this
  have hmaps : ∀ μ ∈ K', ∀ q ∈ S, uT G μ q ∈ Icc 0 G.L := fun μ hμ q hq =>
    uT_mem h hμ (hQU hq.1) hq.2
  obtain ⟨hG0, hG1, hB0, hB1⟩ := bj_data h.hK' h.hsub h.hD
  have g0 : BJ 2 (fun μ q => hestenesBoth G.L (G.G 0 μ) (uT G μ q)) K' S :=
    BJ.comp (hG0.of_le (by norm_num)) hu hmaps
  have g1 : BJ 2 (fun μ q => hestenesBoth G.L (G.G 1 μ) (uT G μ q)) K' S :=
    BJ.comp (hG1.of_le (by norm_num)) hu hmaps
  have b0 : BJ 2 (fun μ q => hestenesBoth G.L (G.B 0 μ) (uT G μ q)) K' S :=
    BJ.comp (hB0.of_le (by norm_num)) hu hmaps
  have b1 : BJ 2 (fun μ q => hestenesBoth G.L (G.B 1 μ) (uT G μ q)) K' S :=
    BJ.comp (hB1.of_le (by norm_num)) hu hmaps
  have hGt : BJ 2 (GtE G) K' S := by
    have := g0.add (ht.mul g1)
    exact BJ.congr_fun (fun μ x => by simp only [GtE]) this
  have hBt : BJ 2 (BtE G) K' S := by
    have := b0.add (ht.mul b1)
    exact BJ.congr_fun (fun μ x => by simp only [BtE]) this
  obtain ⟨g, hg0, hgl⟩ := GtE_lower h
  have h2G : BJ 2 (fun μ q => 2 * GtE G μ q) K' S :=
    (BJ.const (n := 2) (K := K') (S := S) (2 : ℝ)).mul hGt
  have hinv : BJ 2 (fun μ q => (2 * GtE G μ q)⁻¹) K' S :=
    BJ.comp_pos (c := 2 * g) (by linarith) h2G
      (fun μ hμ q hq => by linarith [hgl μ hμ q (hQU hq.1) hq.2])
      (fun y hy => (contDiffAt_inv ℝ hy.ne').contDiffWithinAt)
  obtain ⟨h0, hh0, hhl⟩ := hadamardH_lower h hQ hQU
  have hH : BJ 2 (fun μ (q : (ℝ × ℝ) × ℝ) => hadamardH G μ q.1 q.2) K' S := bj_hadamardH h hQ hQU
  have hisq : BJ 2 (fun μ q => (Real.sqrt (hadamardH G μ q.1 q.2))⁻¹) K' S :=
    BJ.comp_pos (c := h0) hh0 hH (fun μ hμ q hq => hhl μ hμ q.1 hq.1 q.2 hq.2)
      (g := fun y => (Real.sqrt y)⁻¹)
      (fun y hy => ((Real.contDiffAt_sqrt hy.ne').inv (Real.sqrt_pos.mpr hy).ne').contDiffWithinAt)
  constructor
  · have := (b5.sub a5).neg.mul hisq
    exact BJ.congr_fun (fun μ x => by simp only [PhiX, div_eq_mul_inv]) this
  · have hin : BJ 2 (fun μ q => hestenesBoth G.L (G.B 1 μ) (uT G μ q) +
        (q.1.1 - BtE G μ q) * hestenesBoth G.L (G.G 1 μ) (uT G μ q) * (2 * GtE G μ q)⁻¹) K' S :=
      b1.add (((hX.sub hBt).mul g1).mul hinv)
    have := ((b5.sub a5).mul hin).mul hisq
    exact BJ.congr_fun (fun μ x => by simp only [Phit, div_eq_mul_inv]) this

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.bj_Phi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bj_Phi

end FormalResearch.JacobiEigenvectors.TheoremA

end
