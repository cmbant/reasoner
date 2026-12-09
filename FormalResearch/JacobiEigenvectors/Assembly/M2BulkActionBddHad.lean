module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Assembly.M2BulkActionBddData
public import FormalResearch.JacobiEigenvectors.Assembly.M2BulkActionBddInt

/-!
# Paper J, Milestone M2 (bulk action bound): uniform jet bounds of the Hadamard quotient

`hadamardH G μ p s` has a uniform `C^2` jet bound in `(p, s)` on `Q × [0, 1]` (`bj_hadamardH`), and
is uniformly bounded below by a positive constant (`hadamardH_lower`), for `μ` in a compact `K'`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.TheoremA

open Set Filter Topology MeasureTheory FormalResearch.JacobiEigenvectors.Setting
  FormalResearch.JacobiEigenvectors.Charts

variable {Par : Type*} [TopologicalSpace Par]

/-- The lower turning point as a function of `p = (X, t)`. -/
def aT (G : SymbolFamily Par) (μ : Par) (p : ℝ × ℝ) : ℝ :=
  (frozenFamily (truncSM G 1) 1).uMinus (μ, p.2) p.1

/-- The upper turning point as a function of `p = (X, t)`. -/
def bT (G : SymbolFamily Par) (μ : Par) (p : ℝ × ℝ) : ℝ :=
  (frozenFamily (truncSM G 1) 1).uPlus (μ, p.2) p.1

/-- The substitution point `a + (b - a) τ (1 - σ (1 - s))`, `x = (((p, s), σ), τ)`. -/
def cT (G : SymbolFamily Par) (μ : Par) (x : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ) : ℝ :=
  aT G μ x.1.1.1 + (bT G μ x.1.1.1 - aT G μ x.1.1.1) * (x.2 * (1 - x.1.2 * (1 - x.1.1.2)))

/-- Integrand of the Hadamard quotient. -/
def Fint (G : SymbolFamily Par) (μ : Par) (x : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ) : ℝ :=
  -(x.2 * (bT G μ x.1.1.1 - aT G μ x.1.1.1) ^ 2 * Tuufam G μ (x.1.1.1, cT G μ x))

lemma cT_mem {G : SymbolFamily Par} {K K' : Set Par} {t_big Jlo Jhi ε : ℝ}
    (h : BCtx G K K' t_big Jlo Jhi ε) {μ : Par} (hμ : μ ∈ K') {p : ℝ × ℝ}
    (hp : p ∈ URect t_big Jlo Jhi ε) {s σ τ : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hσ : σ ∈ Icc (0 : ℝ) 1)
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    aT G μ p ≤ aT G μ p + (bT G μ p - aT G μ p) * (τ * (1 - σ * (1 - s))) ∧
    aT G μ p + (bT G μ p - aT G μ p) * (τ * (1 - σ * (1 - s))) ≤ bT G μ p ∧
    0 ≤ aT G μ p ∧ bT G μ p ≤ G.L := by
  obtain ⟨d1, d2, d3, -⟩ := root_data h hμ hp
  have hr0 : 0 ≤ τ * (1 - σ * (1 - s)) := mul_nonneg hτ.1 (by nlinarith only [hσ.1, hσ.2, hs.1, hs.2])
  have hr1 : τ * (1 - σ * (1 - s)) ≤ 1 := by
    have h1 : 0 ≤ 1 - σ * (1 - s) := by nlinarith only [hσ.1, hσ.2, hs.1, hs.2]
    have h2 : 1 - σ * (1 - s) ≤ 1 := by nlinarith only [hσ.1, hσ.2, hs.1, hs.2]
    nlinarith only [hτ.1, hτ.2, h1, h2]
  have hba : 0 ≤ bT G μ p - aT G μ p := by unfold aT bT; linarith
  refine ⟨by nlinarith only [hba, hr0], ?_, d1, d3⟩
  nlinarith only [hba, hr1]

/-- Uniform `C^2` jet bound of the integrand `Fint`. -/
lemma bj_Fint {G : SymbolFamily Par} {K K' : Set Par} {t_big Jlo Jhi ε : ℝ}
    (h : BCtx G K K' t_big Jlo Jhi ε) {Q : Set (ℝ × ℝ)} (hQ : IsCompact Q)
    (hQU : Q ⊆ URect t_big Jlo Jhi ε) :
    BJ 2 (Fint G) K' ((((Q ×ˢ Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1)) := by
  set S5 : Set ((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) := ((Q ×ˢ Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1 with hS5
  have hS5c : IsCompact S5 := ((hQ.prod isCompact_Icc).prod isCompact_Icc).prod isCompact_Icc
  have fixedF : ∀ {g : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ → ℝ}, ContDiff ℝ 2 g → BJ 2 (fun (_ : Par) => g) K' S5 :=
    fun {g} hg => BJ.fixed isOpen_univ hg.contDiffOn hS5c (subset_univ _) K'
  have hpP : BJ 2 (fun (_ : Par) (x : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ) => x.1.1.1) K' S5 :=
    BJ.fixed isOpen_univ (by fun_prop : ContDiffOn ℝ 2 (fun x : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ => x.1.1.1) univ)
      hS5c (subset_univ _) K'
  have hs : BJ 2 (fun (_ : Par) (x : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ) => x.1.1.2) K' S5 := fixedF (by fun_prop)
  have hσ : BJ 2 (fun (_ : Par) (x : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ) => x.1.2) K' S5 := fixedF (by fun_prop)
  have hτ : BJ 2 (fun (_ : Par) (x : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ) => x.2) K' S5 := fixedF (by fun_prop)
  have hmapP : ∀ μ ∈ K', ∀ x ∈ S5, (fun x : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ => x.1.1.1) x ∈ Q :=
    fun _ _ x hx => hx.1.1.1
  obtain ⟨hA, hB⟩ := bj_turning h hQ hQU
  have a5 : BJ 2 (fun μ (x : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ) => aT G μ x.1.1.1) K' S5 := BJ.comp hA hpP hmapP
  have b5 : BJ 2 (fun μ (x : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ) => bT G μ x.1.1.1) K' S5 := BJ.comp hB hpP hmapP
  have one : BJ 2 (fun (_ : Par) (_ : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ) => (1 : ℝ)) K' S5 := BJ.const 1
  have hc : BJ 2 (cT G) K' S5 := by
    have := a5.add ((b5.sub a5).mul (hτ.mul (one.sub (hσ.mul (one.sub hs)))))
    exact BJ.congr_fun (fun μ x => by simp only [cT]) this
  have hin : BJ 2 (fun μ (x : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ) => (x.1.1.1, cT G μ x)) K' S5 := by
    have := (BJ.clm_comp (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ) hpP).add
      (BJ.clm_comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ) hc)
    exact BJ.congr_fun (fun μ x => by simp) this
  have hS3E : IsCompact (Q ×ˢ Icc 0 G.L) := hQ.prod isCompact_Icc
  have hTuu := bj_Tuu h.hK' h.hsub h.hD hS3E (fun q hq => hq.2)
  have hmaps : ∀ μ ∈ K', ∀ x ∈ S5, (x.1.1.1, cT G μ x) ∈ Q ×ˢ Icc 0 G.L := by
    intro μ hμ x hx
    have hp := hx.1.1.1
    obtain ⟨c1, c2, c3, c4⟩ := cT_mem h hμ (hQU hp) hx.1.1.2 hx.1.2 hx.2
    exact ⟨hp, ⟨c3.trans (c1.trans (le_refl _)), c2.trans c4⟩⟩
  have hTc := BJ.comp hTuu hin hmaps
  have := (hτ.mul (((b5.sub a5).mul (b5.sub a5)).mul hTc)).neg
  exact BJ.congr_fun (fun μ x => by simp only [Fint]; ring) this

/-- The double integral of `Fint` has a uniform `C^2` jet bound on `Q × [0, 1]`. -/
lemma bj_Hint {G : SymbolFamily Par} {K K' : Set Par} {t_big Jlo Jhi ε : ℝ}
    (h : BCtx G K K' t_big Jlo Jhi ε) {Q : Set (ℝ × ℝ)} (hQ : IsCompact Q)
    (hQU : Q ⊆ URect t_big Jlo Jhi ε) :
    BJ 2 (fun μ (x : (ℝ × ℝ) × ℝ) => ∫ σ in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..1, Fint G μ ((x, σ), τ))
      K' (Q ×ˢ Icc (0 : ℝ) 1) := by
  have F5 := bj_Fint h hQ hQU
  have g1 := BJ.integral (w := fun _ => (1 : ℝ)) intervalIntegrable_const F5
  have g2 := BJ.integral (w := fun _ => (1 : ℝ)) intervalIntegrable_const g1
  exact BJ.congr_fun (fun μ x => by simp only [one_mul]) g2

lemma cT_mem_Ioo {G : SymbolFamily Par} {K K' : Set Par} {t_big Jlo Jhi ε : ℝ}
    (h : BCtx G K K' t_big Jlo Jhi ε) {μ : Par} (hμ : μ ∈ K') {p : ℝ × ℝ}
    (hp : p ∈ URect t_big Jlo Jhi ε) {s σ τ : ℝ} (hs : s ∈ Ioo (-(1 / 16 : ℝ)) (1 + 1 / 16))
    (hσ : σ ∈ Icc (0 : ℝ) 1) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    aT G μ p + (bT G μ p - aT G μ p) * (τ * (1 - σ * (1 - s))) ∈
      Ioo (-(G.L / 16)) (G.L + G.L / 16) := by
  obtain ⟨d1, d2, d3, -⟩ := root_data h hμ hp
  have hba : 0 < bT G μ p - aT G μ p := by unfold aT bT; linarith
  have ha : 0 ≤ aT G μ p := d1
  have hb : bT G μ p ≤ G.L := d3
  have hq : -(1 / 16 : ℝ) < 1 - σ * (1 - s) ∧ 1 - σ * (1 - s) < 1 + 1 / 16 := by
    constructor <;> nlinarith only [hσ.1, hσ.2, hs.1, hs.2]
  have hr : -(1 / 16 : ℝ) < τ * (1 - σ * (1 - s)) ∧ τ * (1 - σ * (1 - s)) < 1 + 1 / 16 := by
    constructor <;> nlinarith only [hτ.1, hτ.2, hq.1, hq.2]
  have h1 : 0 < (bT G μ p - aT G μ p) * (τ * (1 - σ * (1 - s)) + 1 / 16) :=
    mul_pos hba (by linarith [hr.1])
  have h2 : 0 < (bT G μ p - aT G μ p) * (1 + 1 / 16 - τ * (1 - σ * (1 - s))) :=
    mul_pos hba (by linarith [hr.2])
  constructor <;> nlinarith only [h1, h2, ha, hb, hba]

lemma hadamardH_eq_Hint {G : SymbolFamily Par} {K K' : Set Par} {t_big Jlo Jhi ε : ℝ}
    (h : BCtx G K K' t_big Jlo Jhi ε) {μ : Par} (hμ : μ ∈ K') {p : ℝ × ℝ}
    (hp : p ∈ URect t_big Jlo Jhi ε) {s : ℝ} (hs : s ∈ Ioo (-(1 / 16 : ℝ)) (1 + 1 / 16)) :
    hadamardH G μ p s = ∫ σ in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..1, Fint G μ (((p, s), σ), τ) := by
  unfold hadamardH
  refine intervalIntegral.integral_congr fun σ hσ => intervalIntegral.integral_congr fun τ hτ => ?_
  rw [uIcc_of_le zero_le_one] at hσ hτ
  have hc := cT_mem_Ioo h hμ hp hs hσ hτ
  have e := deriv_deriv_Te_eq h.hD (h.hsub hμ) p hc
  exact congrArg (fun z => -(τ * (bT G μ p - aT G μ p) ^ 2 * z)) e

/-- Uniform `C^2` jet bound of the Hadamard quotient on `Q × [0, 1]`. -/
lemma bj_hadamardH {G : SymbolFamily Par} {K K' : Set Par} {t_big Jlo Jhi ε : ℝ}
    (h : BCtx G K K' t_big Jlo Jhi ε) {Q : Set (ℝ × ℝ)} (hQ : IsCompact Q)
    (hQU : Q ⊆ URect t_big Jlo Jhi ε) :
    BJ 2 (fun μ (x : (ℝ × ℝ) × ℝ) => hadamardH G μ x.1 x.2) K' (Q ×ˢ Icc (0 : ℝ) 1) := by
  refine BJ.congr_nhds (fun μ hμ x hx => ?_) (bj_Hint h hQ hQU)
  have hW : IsOpen (URect t_big Jlo Jhi ε ×ˢ Ioo (-(1 / 16 : ℝ)) (1 + 1 / 16)) :=
    (isOpen_URect _ _ _ _).prod isOpen_Ioo
  have hxW : x ∈ URect t_big Jlo Jhi ε ×ˢ Ioo (-(1 / 16 : ℝ)) (1 + 1 / 16) :=
    ⟨hQU hx.1, ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩⟩
  filter_upwards [hW.mem_nhds hxW] with y hy
  exact hadamardH_eq_Hint h hμ hy.1 hy.2


/-- Continuity of the Hadamard quotient in `(μ, p, s)` on `K' × Q × [0, 1]`. -/
lemma continuousOn_hadamardH {G : SymbolFamily Par} {K K' : Set Par} {t_big Jlo Jhi ε : ℝ}
    (h : BCtx G K K' t_big Jlo Jhi ε) {Q : Set (ℝ × ℝ)} (hQU : Q ⊆ URect t_big Jlo Jhi ε) :
    ContinuousOn (fun z : Par × ((ℝ × ℝ) × ℝ) => hadamardH G z.1 z.2.1 z.2.2)
      (K' ×ˢ (Q ×ˢ Icc (0 : ℝ) 1)) := by
  obtain ⟨hca0, hcb0⟩ := turning_continuousOn_frozen h.hsub h.hD h.hH h.hband
  have hca : ContinuousOn (fun q : Par × (ℝ × ℝ) => aT G q.1 q.2) (K' ×ˢ URect t_big Jlo Jhi ε) := hca0
  have hcb : ContinuousOn (fun q : Par × (ℝ × ℝ) => bT G q.1 q.2) (K' ×ˢ URect t_big Jlo Jhi ε) := hcb0
  have hTuu := (continuousOn_TuExp h.hD).2
  obtain ⟨A, hA⟩ : ∃ A : Set (Par × ((ℝ × ℝ) × ℝ)), A = K' ×ˢ (Q ×ˢ Icc (0 : ℝ) 1) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Set ((Par × ((ℝ × ℝ) × ℝ)) × ℝ × ℝ),
      B = A ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := ⟨_, rfl⟩
  have hzB : ∀ z ∈ B, z.1.1 ∈ K' ∧ z.1.2.1 ∈ Q ∧ z.1.2.2 ∈ Icc (0 : ℝ) 1 ∧ z.2.1 ∈ Icc (0 : ℝ) 1 ∧
      z.2.2 ∈ Icc (0 : ℝ) 1 := by
    intro z hz
    rw [hB, hA] at hz
    exact ⟨hz.1.1, hz.1.2.1, hz.1.2.2, hz.2.1, hz.2.2⟩
  rw [← hA]
  have hg : ContinuousOn (fun z : (Par × ((ℝ × ℝ) × ℝ)) × ℝ × ℝ => (z.1.1, z.1.2.1)) B := by fun_prop
  have hgm : ∀ z ∈ B, (z.1.1, z.1.2.1) ∈ K' ×ˢ URect t_big Jlo Jhi ε := fun z hz =>
    ⟨(hzB z hz).1, hQU (hzB z hz).2.1⟩
  have ha : ContinuousOn (fun z : (Par × ((ℝ × ℝ) × ℝ)) × ℝ × ℝ => aT G z.1.1 z.1.2.1) B := by
    have := hca.comp hg (fun z hz => hgm z hz)
    simpa only [Function.comp_def] using this
  have hb : ContinuousOn (fun z : (Par × ((ℝ × ℝ) × ℝ)) × ℝ × ℝ => bT G z.1.1 z.1.2.1) B := by
    have := hcb.comp hg (fun z hz => hgm z hz)
    simpa only [Function.comp_def] using this
  have h1 : ContinuousOn (fun z : (Par × ((ℝ × ℝ) × ℝ)) × ℝ × ℝ => z.2.2 * (1 - z.2.1 * (1 - z.1.2.2))) B := by
    fun_prop
  have hc : ContinuousOn (fun z : (Par × ((ℝ × ℝ) × ℝ)) × ℝ × ℝ => aT G z.1.1 z.1.2.1 +
      (bT G z.1.1 z.1.2.1 - aT G z.1.1 z.1.2.1) * (z.2.2 * (1 - z.2.1 * (1 - z.1.2.2)))) B :=
    ha.add ((hb.sub ha).mul h1)
  have hgg : ContinuousOn (fun z : (Par × ((ℝ × ℝ) × ℝ)) × ℝ × ℝ => (z.1.1, (z.1.2.1, aT G z.1.1 z.1.2.1 +
      (bT G z.1.1 z.1.2.1 - aT G z.1.1 z.1.2.1) * (z.2.2 * (1 - z.2.1 * (1 - z.1.2.2)))))) B :=
    ContinuousOn.prodMk (by fun_prop) (ContinuousOn.prodMk (by fun_prop) hc)
  have hmaps : ∀ z ∈ B, (z.1.1, (z.1.2.1, aT G z.1.1 z.1.2.1 +
      (bT G z.1.1 z.1.2.1 - aT G z.1.1 z.1.2.1) * (z.2.2 * (1 - z.2.1 * (1 - z.1.2.2))))) ∈
      K ×ˢ (univ ×ˢ Icc 0 G.L) := by
    intro z hz
    obtain ⟨z1, z2, z3, z4, z5⟩ := hzB z hz
    obtain ⟨c1, c2, c3, c4⟩ := cT_mem h z1 (hQU z2) z3 z4 z5
    exact ⟨h.hsub z1, trivial, c3.trans c1, c2.trans c4⟩
  have hT := hTuu.comp hgg hmaps
  have h2 : ContinuousOn (fun z : (Par × ((ℝ × ℝ) × ℝ)) × ℝ × ℝ => z.2.2) B := by fun_prop
  have hT' : ContinuousOn (fun z : (Par × ((ℝ × ℝ) × ℝ)) × ℝ × ℝ => TuuExp G z.1.1 z.1.2.1
      (aT G z.1.1 z.1.2.1 + (bT G z.1.1 z.1.2.1 - aT G z.1.1 z.1.2.1) *
        (z.2.2 * (1 - z.2.1 * (1 - z.1.2.2))))) B := by
    simpa only [Function.comp_def] using hT
  have hφ : ContinuousOn (fun z : (Par × ((ℝ × ℝ) × ℝ)) × ℝ × ℝ =>
      -(z.2.2 * (bT G z.1.1 z.1.2.1 - aT G z.1.1 z.1.2.1) ^ 2 * TuuExp G z.1.1 z.1.2.1
        (aT G z.1.1 z.1.2.1 + (bT G z.1.1 z.1.2.1 - aT G z.1.1 z.1.2.1) *
          (z.2.2 * (1 - z.2.1 * (1 - z.1.2.2)))))) B :=
    ContinuousOn.neg (ContinuousOn.mul (ContinuousOn.mul h2 (ContinuousOn.pow (ContinuousOn.sub hb ha) 2)) hT')
  have hint := continuousOn_double_integral (A := A)
    (φ := fun x σ τ => -(τ * (bT G x.1 x.2.1 - aT G x.1 x.2.1) ^ 2 * TuuExp G x.1 x.2.1
      (aT G x.1 x.2.1 + (bT G x.1 x.2.1 - aT G x.1 x.2.1) * (τ * (1 - σ * (1 - x.2.2)))))) (hB ▸ hφ)
  refine hint.congr fun x hx => ?_
  have hx' : x ∈ K' ×ˢ (Q ×ˢ Icc (0 : ℝ) 1) := hA ▸ hx
  unfold hadamardH
  refine intervalIntegral.integral_congr fun σ hσ => intervalIntegral.integral_congr fun τ hτ => ?_
  rw [uIcc_of_le zero_le_one] at hσ hτ
  obtain ⟨c1, c2, c3, c4⟩ := cT_mem h hx'.1 (hQU hx'.2.1) hx'.2.2 hσ hτ
  have hcL : aT G x.1 x.2.1 + (bT G x.1 x.2.1 - aT G x.1 x.2.1) * (τ * (1 - σ * (1 - x.2.2))) ∈ Icc 0 G.L :=
    ⟨c3.trans c1, c2.trans c4⟩
  have e := (te_deriv_exp h.hD (h.hsub hx'.1) x.2.1 hcL).2
  exact congrArg (fun z => -(τ * (bT G x.1 x.2.1 - aT G x.1 x.2.1) ^ 2 * z)) e

/-- Uniform positive lower bound of the Hadamard quotient on `K' × Q × [0, 1]`. -/
lemma hadamardH_lower {G : SymbolFamily Par} {K K' : Set Par} {t_big Jlo Jhi ε : ℝ}
    (h : BCtx G K K' t_big Jlo Jhi ε) {Q : Set (ℝ × ℝ)} (hQ : IsCompact Q)
    (hQU : Q ⊆ URect t_big Jlo Jhi ε) :
    ∃ h0 : ℝ, 0 < h0 ∧ ∀ μ ∈ K', ∀ p ∈ Q, ∀ s ∈ Icc (0 : ℝ) 1, h0 ≤ hadamardH G μ p s := by
  rcases (K' ×ˢ (Q ×ˢ Icc (0 : ℝ) 1)).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun μ hμ p hp s hs => ?_⟩
    have hmem : (μ, (p, s)) ∈ K' ×ˢ (Q ×ˢ Icc (0 : ℝ) 1) := ⟨hμ, hp, hs⟩
    rw [he] at hmem
    exact absurd hmem (Set.notMem_empty _)
  obtain ⟨x0, hx0, hmin⟩ := (h.hK'.prod (hQ.prod isCompact_Icc)).exists_isMinOn hne
    (continuousOn_hadamardH h hQU)
  refine ⟨hadamardH G x0.1 x0.2.1 x0.2.2, hadamardH_pos h.hsub h.hD h.hH h.hband hx0.1 (hQU hx0.2.1) hx0.2.2,
    fun μ hμ p hp s hs => ?_⟩
  exact (isMinOn_iff.mp hmin) (μ, (p, s)) (show (μ, (p, s)) ∈ K' ×ˢ (Q ×ˢ Icc (0 : ℝ) 1) from ⟨hμ, hp, hs⟩)

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.bj_hadamardH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bj_hadamardH

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.hadamardH_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hadamardH_lower

end FormalResearch.JacobiEigenvectors.TheoremA

end
