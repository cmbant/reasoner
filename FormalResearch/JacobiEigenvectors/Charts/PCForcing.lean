module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.PCFlowTaylor
public import FormalResearch.JacobiEigenvectors.Charts.PCCoordSoft
public import FormalResearch.JacobiEigenvectors.Charts.WeberCoordBulkC4Jets
public import FormalResearch.JacobiEigenvectors.Charts.WeberCoordSoftModel
public import FormalResearch.JacobiEigenvectors.Charts.BulkWeberCorrector
public import FormalResearch.JacobiEigenvectors.TheoremA.BandFacts

/-!
# Paper J, charts (Phase III, soft S2): the first-order PC forcing `f₂`, shift `μ₂`, and corrector `B̂₁`

Source: `charts.tex` `lem:cha-PCcoord` (2), `eq:cha-defect-odd`, `eq:cha-weberOlver`, `eq:cha-mu2r`;
`app_engine.tex` (`thm:cha-PC`).

* `SoftPCCoordC6Data` / `SoftPCCoordC6`: named `Prop` packaging the WP4 `C^6` and exported
  dispersion-identity upgrade of `exists_soft_pc_coord` (`Charts/PCCoordSoft.lean`, `lem:cha-PCcoord` (1)).
* `pcP0`, `pcP2`, `pcQ2`: the exact `h^0` and `h^2` Taylor coefficients of the interior PC symbols
  `pcPP` and `weberQQ` in shifted coordinate `x = u - u_c`.
* `pcForcing2X`: the explicit first-order forcing `f₂^{(x)}(u) = -2 * pcDefectA2Zero / (ζ' * √V̄₀)`.
* `exists_zetaInv_jetFam3`: `C^3` `JetFam` regularity of the inverse coordinate `x = ζ⁻¹(μ, α, z)`
  on `[-R_z, R_z]` (`R_z = d_- η / 2`).
* `exists_pc_mu2_B1hat`: constructs `(μ₂, B̂₁)` via `exists_soft_pc_shift_corr` (`Charts/PCCoordSoft.lean`)
  with uniform `C^1` bounds, joint continuity, and the exact turning-point cancellation identity
  `pcDefectA2Zero - μ₂ ζ' √V̄₀ = -(1/2) ζ' √V̄₀ ((ζ² - 4 μ₀) ∂_z B̂₁(ζ) + ζ B̂₁(ζ))`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology Real
open FormalResearch.JacobiEigenvectors.Setting
open FormalResearch.JacobiEigenvectors.Engine
open FormalResearch.JacobiEigenvectors.TheoremA

/-! ### Section 1: Shifted interior PC symbols and `SoftPCCoordC6` -/

/-- Leading interior PC bond symbol `P₀(x) = √(E₀(u_c + x))` in shifted coordinate `x = u - u_c`. -/
def pcP0 {Par : Type*} (F : SymbolFamily Par) (uc : Par → ℝ) (μ : Par) (x : ℝ) : ℝ :=
  Real.sqrt (E0 F.L (F.G 0 μ) (uc μ + x))

/-- Second-order interior PC bond symbol `P₂(x) = (u_c + x)(L - (u_c + x)) G₂(u_c + x) / (2 P₀(x))`. -/
def pcP2 {Par : Type*} (F : SymbolFamily Par) (uc : Par → ℝ) (μ : Par) (x : ℝ) : ℝ :=
  (uc μ + x) * (F.L - (uc μ + x)) * F.G 2 μ (uc μ + x) / (2 * pcP0 F uc μ x)

/-- Second-order interior PC diagonal symbol `Q₂(x) = -B₂(u_c + x)`. -/
def pcQ2 {Par : Type*} (F : SymbolFamily Par) (uc : Par → ℝ) (μ : Par) (x : ℝ) : ℝ :=
  -F.B 2 μ (uc μ + x)

/-- `pcDefectA2Zero` evaluated at the jets of `(P0, P2, Q2, pcG0, ζ)` at `u`. -/
def pcDefectA2ZeroAt (P0 P2 Q2 ζ : ℝ → ℝ) (μ0 u : ℝ) : ℝ :=
  pcDefectA2Zero (P0 u) (deriv P0 u) (deriv^[2] P0 u) (P2 u) (Q2 u)
    (pcG0 P0 ζ μ0 u) (deriv (pcG0 P0 ζ μ0) u) (deriv^[2] (pcG0 P0 ζ μ0) u)
    (ζ u) (deriv ζ u) (deriv^[2] ζ u) (deriv^[3] ζ u) μ0

/-- First-order PC forcing in the physical coordinate `x = u - u_c`:
`f₂^{(x)}(u) = -2 * pcDefectA2ZeroAt(u) / (ζ'(u) * √(pcV0bar(u)))`. -/
def pcForcing2X (P0 P2 Q2 ζ : ℝ → ℝ) (μ0 u : ℝ) : ℝ :=
  -2 * pcDefectA2ZeroAt P0 P2 Q2 ζ μ0 u / (deriv ζ u * Real.sqrt (pcV0bar P0 ζ μ0 u))

/-- **Named upstream Phase-II coordinate premise (`lem:cha-PCcoord` (1) at `C^6` with exported
dispersion identity)**: packages the output of `exists_soft_pc_coord` (`Charts/PCCoordSoft.lean`)
upgraded from `C^3` to a `C^6` `JetFam` on a slightly thickened collar `[-2η - ε, 2η + ε]`
together with the exact leading dispersion identity `pcLanger0 (pcP0) ζ μ₀ = bandHi - α - B₀`. -/
structure SoftPCCoordC6Data {Par : Type*} [TopologicalSpace Par] (F : SymbolFamily Par)
    (K : Set Par) (η : ℝ) (uc : Par → ℝ) where
  δ0 : ℝ
  dm : ℝ
  dp : ℝ
  cZ : ℝ
  Cmu : ℝ
  cz1 : ℝ
  cmu0 : ℝ
  Cmu0 : ℝ
  cT : ℝ
  ε : ℝ
  zeta : Par → ℝ → ℝ → ℝ
  mu0 : Par → ℝ → ℝ
  hδ0 : 0 < δ0
  hdm : 0 < dm
  hdmp : dm ≤ dp
  hcZ : 0 < cZ
  hCmu : 0 ≤ Cmu
  hcz1 : 0 < cz1
  hcmu0 : 0 < cmu0
  hCmu0 : cmu0 ≤ Cmu0
  hcT : 0 < cT
  hε : 0 < ε
  delta0_small : 2 * cZ ^ 2 * Cmu0 * δ0 ≤ cmu0 ^ 2
  uc_eps : ∀ μ ∈ K, 0 < uc μ - 2 * η - ε ∧ uc μ + 2 * η + ε < F.L
  zeta_deriv : ∀ μ ∈ K, ∀ α, |α| ≤ δ0 → ∀ x, |x| ≤ 2 * η → dm ≤ deriv (zeta μ α) x ∧ deriv (zeta μ α) x ≤ dp
  zeta_alpha : ∀ μ ∈ K, ∀ α, |α| ≤ δ0 → |zeta μ α 0| ≤ cZ * |α|
  mu0_bd : ∀ μ ∈ K, ∀ α, |α| ≤ δ0 → |mu0 μ α| ≤ Cmu
  zeta_far : ∀ μ ∈ K, ∀ α, |α| ≤ δ0 → ∀ x, |x| ≤ 2 * η → η / 4 ≤ |x| →
    4 * max (mu0 μ α) 0 + cz1 ≤ zeta μ α x ^ 2
  zeta_far_out : ∀ μ ∈ K, ∀ α, |α| ≤ δ0 → ∀ x, 2 * η ≤ |x| → 0 ≤ uc μ + x → uc μ + x ≤ F.L →
    4 * max (mu0 μ α) 0 + cz1 ≤ zeta μ α x ^ 2
  zeta_sign_out : ∀ μ ∈ K, ∀ α, |α| ≤ δ0 → ∀ x, η / 4 ≤ |x| → 0 ≤ uc μ + x → uc μ + x ≤ F.L →
    (x < 0 → zeta μ α x ≤ 0) ∧ (0 < x → 0 ≤ zeta μ α x)
  mu0_zero : ∀ μ ∈ K, mu0 μ 0 = 0
  mu0_deriv : ∀ μ ∈ K, ContDiff ℝ 1 (mu0 μ) ∧ 0 < deriv (mu0 μ) 0
  mu0_slope : ∀ μ ∈ K, ∀ α, |α| ≤ δ0 → cmu0 ≤ deriv (mu0 μ) α ∧ deriv (mu0 μ) α ≤ Cmu0
  mu0_S0 : ∀ μ ∈ K, ∀ X, X ≤ F.bandHi μ → F.bandHi μ - X ≤ δ0 →
    Real.pi * mu0 μ (F.bandHi μ - X) =
      ∫ u in (0 : ℝ)..F.L, Real.arccos ((X - F.B 0 μ u) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) u)))
  zeta_T : ∀ μ ∈ K, ∀ α, |α| ≤ δ0 → ∀ x, |x| ≤ 2 * η → 0 ≤ uc μ + x → uc μ + x ≤ F.L →
    Tfun F.L (F.G 0 μ) (F.B 0 μ) (F.bandHi μ - α) (uc μ + x) ≤ 0 →
    cT * (-Tfun F.L (F.G 0 μ) (F.B 0 μ) (F.bandHi μ - α) (uc μ + x)) ≤ zeta μ α x ^ 2 / 4 - mu0 μ α
  zeta_jet : JetFam (K ×ˢ Icc (-δ0) δ0) (Icc (-2 * η - ε) (2 * η + ε)) 6 (fun p => zeta p.1 p.2)
  mu0_cont : ContinuousOn (fun p : Par × ℝ => mu0 p.1 p.2) (K ×ˢ Icc (-δ0) δ0)
  disp : ∀ μ ∈ K, ∀ α ∈ Icc (-δ0) δ0, ∀ x ∈ Icc (-2 * η) (2 * η),
    pcLanger0 (pcP0 F uc μ) (zeta μ α) (mu0 μ α) x = F.bandHi μ - α - F.B 0 μ (uc μ + x)

/-- Named `Prop` wrapper for `SoftPCCoordC6Data`. -/
def SoftPCCoordC6 {Par : Type*} [TopologicalSpace Par] (F : SymbolFamily Par)
    (K : Set Par) (η : ℝ) (uc : Par → ℝ) : Prop :=
  Nonempty (SoftPCCoordC6Data F K η uc)

/-! ### Section 2: `JetFam` composition and `C^3` inverse of `ζ` -/

/-- Right-composition of `JetFam`s: if `φ` is a `C^k` jet family on `I` and `g` is a `C^k` jet
family on `J` mapping `S × J` into the interior of `I`, then `φ ∘ g` is a `C^k` jet family on `J`. -/
lemma JetFam.comp_right {Q : Type*} [TopologicalSpace Q] {S : Set Q} {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) :
    ∀ (k : ℕ) {φ g : Q → ℝ → ℝ},
      JetFam S (Icc a b) k φ → JetFam S (Icc c d) k g →
      (∀ p ∈ S, ∀ z ∈ Icc c d, g p z ∈ Ioo a b) →
      JetFam S (Icc c d) k (fun p z => φ p (g p z)) := by
  intro k
  induction k with
  | zero =>
    intro φ g hφ hg hmem
    have hcont : ContinuousOn (fun w : Q × ℝ => φ w.1 (g w.1 w.2)) (S ×ˢ Icc c d) :=
      (hφ.cont.comp (continuousOn_fst.prodMk hg.cont)
        (fun w hw => ⟨hw.1, (hmem w.1 hw.1 w.2 hw.2).1.le, (hmem w.1 hw.1 w.2 hw.2).2.le⟩))
    refine ⟨fun p hp => contDiffOn_zero.mpr (((hφ.1 p hp).continuousOn).comp ((hg.1 p hp).continuousOn)
      (fun z hz => ⟨(hmem p hp z hz).1.le, (hmem p hp z hz).2.le⟩)), fun j hj => ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0
    simpa only [iteratedDerivWithin_zero] using hcont
  | succ k ih =>
    intro φ g hφ hg hmem
    have hJ : UniqueDiffOn ℝ (Icc c d) := uniqueDiffOn_Icc hcd
    have hI : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
    have h0 := ih (hφ.mono_order (Nat.le_succ k)) (hg.mono_order (Nat.le_succ k)) hmem
    have hder : ∀ p ∈ S, ∀ z ∈ Icc c d,
        HasDerivWithinAt (fun t => φ p (g p t))
          (derivWithin (φ p) (Icc a b) (g p z) * derivWithin (g p) (Icc c d) z) (Icc c d) z := by
      intro p hp z hz
      have hgz := hmem p hp z hz
      have hdφ : HasDerivAt (φ p) (derivWithin (φ p) (Icc a b) (g p z)) (g p z) :=
        ((hφ.differentiableOn hp) (g p z) ⟨hgz.1.le, hgz.2.le⟩).hasDerivWithinAt.hasDerivAt
          (Icc_mem_nhds hgz.1 hgz.2)
      have hdg : HasDerivWithinAt (g p) (derivWithin (g p) (Icc c d) z) (Icc c d) z :=
        ((hg.differentiableOn hp) z hz).hasDerivWithinAt
      exact hdφ.comp_hasDerivWithinAt z hdg
    refine JetFam.of_deriv hJ h0.cont (fun p hp z hz => (hder p hp z hz).differentiableWithinAt) ?_
    have hdφJ : JetFam S (Icc c d) k (fun p z => derivWithin (φ p) (Icc a b) (g p z)) :=
      ih (hφ.deriv hI) (hg.mono_order (Nat.le_succ k)) hmem
    have hdgJ : JetFam S (Icc c d) k (fun p => derivWithin (g p) (Icc c d)) := hg.deriv hJ
    refine (hdφJ.mul hJ k hdgJ).congr fun p hp z hz => ?_
    exact ((hder p hp z hz).derivWithin (hJ z hz)).symm

/-- Iterated `derivWithin` on `Icc a b` agrees with iterated `deriv` at interior points. -/
lemma iteratedDerivWithin_eq_iterate_deriv_of_mem_Ioo {f : ℝ → ℝ} {a b : ℝ} :
    ∀ (j : ℕ), ∀ {x : ℝ}, x ∈ Ioo a b →
      iteratedDerivWithin j f (Icc a b) x = deriv^[j] f x := by
  intro j
  induction j with
  | zero => intro x _; simp
  | succ j ih =>
    intro x hx
    rw [iteratedDerivWithin_succ, Function.iterate_succ_apply',
      derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
    exact Filter.EventuallyEq.deriv_eq
      (Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy => ih hy)

/-- `JetFam` of `deriv^[j] φ` on a strictly interior subinterval `Icc c d ⊂ Ioo a b`. -/
lemma JetFam.iterate_deriv_interior {Q : Type*} [TopologicalSpace Q] {S : Set Q} {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) (hac : a < c) (hdb : d < b) {k : ℕ} {φ : Q → ℝ → ℝ}
    (j : ℕ) (hφ : JetFam S (Icc a b) (k + j) φ) :
    JetFam S (Icc c d) k (fun p x => _root_.deriv^[j] (φ p) x) := by
  have hsub : Icc c d ⊆ Icc a b := Icc_subset_Icc hac.le hdb.le
  have hI : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hJ : UniqueDiffOn ℝ (Icc c d) := uniqueDiffOn_Icc hcd
  have hiter : ∀ m : ℕ, ∀ (r : ℕ), JetFam S (Icc a b) (r + m) φ →
      JetFam S (Icc a b) r (fun p => iteratedDerivWithin m (φ p) (Icc a b)) := by
    intro m
    induction m with
    | zero =>
      intro r h
      exact h.congr fun p _ x _ => by simp [iteratedDerivWithin_zero]
    | succ m ih =>
      intro r h
      have h1 := ih (r + 1) (by simpa only [Nat.add_assoc, Nat.add_comm 1 m] using h)
      refine (h1.deriv hI).congr fun p _ x _ => ?_
      rw [iteratedDerivWithin_succ]
  have hbase := (hiter j k hφ).restrict hI hJ hsub
  refine hbase.congr fun p _ x hx => ?_
  exact iteratedDerivWithin_eq_iterate_deriv_of_mem_Ioo j ⟨lt_of_lt_of_le hac hx.1, lt_of_le_of_lt hx.2 hdb⟩

/-- `JetFam` pullback along `p ↦ (p.1, uc p.1 + x)` from `[0, L]` to `[a, b]`. -/
lemma JetFam.shift_uc {Par : Type*} [TopologicalSpace Par] {K : Set Par} {A : Set ℝ}
    {L a b : ℝ} (hL : 0 < L) (hab : a < b) (k : ℕ) {uc : Par → ℝ}
    (huc_cont : ContinuousOn uc K) {φ : Par → ℝ → ℝ}
    (hφ : JetFam K (Icc 0 L) k φ)
    (hmem : ∀ μ ∈ K, ∀ x ∈ Icc a b, uc μ + x ∈ Ioo 0 L) :
    JetFam (K ×ˢ A) (Icc a b) k (fun p x => φ p.1 (uc p.1 + x)) := by
  have hφ' : JetFam (K ×ˢ A) (Icc 0 L) k (fun p => φ p.1) := by
    refine ⟨fun p hp => hφ.1 p.1 hp.1, fun j hj => ?_⟩
    exact (hφ.2 j hj).comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousOn
      (fun w hw => ⟨hw.1.1, hw.2⟩)
  have hJ : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have huc' : ContinuousOn (fun p : Par × ℝ => uc p.1) (K ×ˢ A) :=
    huc_cont.comp continuousOn_fst (fun p hp => hp.1)
  have hg : JetFam (K ×ˢ A) (Icc a b) k (fun p x => uc p.1 + x) :=
    (JetFam.const hJ huc' k).add hJ (JetFam.id hJ k)
  exact JetFam.comp_right hL hab k hφ' hg (fun p hp x hx => hmem p.1 hp.1 x hx)

/-- **Existence and `C^3` `JetFam` regularity of the inverse coordinate `x = ζ⁻¹(μ, α, z)`**
on `Icc (-Rz) Rz`, mapping strictly into `Ioo (-η) η`. -/
lemma exists_zetaInv_jetFam3 {Par : Type*} [TopologicalSpace Par] {K : Set Par}
    {δ1 η ε dm dp Rz : ℝ} (hη : 0 < η) (hε : 0 < ε) (hdm : 0 < dm) (hRz : 0 < Rz)
    {ζ : Par → ℝ → ℝ → ℝ}
    (hζ_jet : JetFam (K ×ˢ Icc (-δ1) δ1) (Icc (-2 * η - ε) (2 * η + ε)) 6 (fun p => ζ p.1 p.2))
    (hζ_deriv : ∀ μ ∈ K, ∀ α ∈ Icc (-δ1) δ1, ∀ x ∈ Icc (-η) η, dm ≤ deriv (ζ μ α) x ∧ deriv (ζ μ α) x ≤ dp)
    (hζ_lo : ∀ μ ∈ K, ∀ α ∈ Icc (-δ1) δ1, ζ μ α (-η) < -Rz)
    (hζ_hi : ∀ μ ∈ K, ∀ α ∈ Icc (-δ1) δ1, Rz < ζ μ α η) :
    ∃ ζInv : Par → ℝ → ℝ → ℝ,
      (∀ μ ∈ K, ∀ α ∈ Icc (-δ1) δ1, ∀ z ∈ Icc (-Rz) Rz,
        ζInv μ α z ∈ Ioo (-η) η ∧ ζ μ α (ζInv μ α z) = z) ∧
      (∀ μ ∈ K, ∀ α ∈ Icc (-δ1) δ1, ∀ x ∈ Icc (-η) η, ζ μ α x ∈ Icc (-Rz) Rz →
        ζInv μ α (ζ μ α x) = x) ∧
      JetFam (K ×ˢ Icc (-δ1) δ1) (Icc (-Rz) Rz) 3 (fun p => ζInv p.1 p.2) := by
  set KP := K ×ˢ Icc (-δ1) δ1
  set E := Icc (-2 * η - ε) (2 * η + ε)
  set I := Icc (-η) η
  set J := Icc (-Rz) Rz
  have hE_lt : -2 * η - ε < 2 * η + ε := by linarith
  have hI_lt : -η < η := by linarith
  have hJ_lt : -Rz < Rz := by linarith
  have hE_u : UniqueDiffOn ℝ E := uniqueDiffOn_Icc hE_lt
  have hJ_u : UniqueDiffOn ℝ J := uniqueDiffOn_Icc hJ_lt
  have hI_sub_Eoo : ∀ x ∈ I, x ∈ Ioo (-2 * η - ε) (2 * η + ε) := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hζ_contI : ∀ μ ∈ K, ∀ α ∈ Icc (-δ1) δ1, ContinuousOn (ζ μ α) I := fun μ hμ α hα =>
    ((hζ_jet.1 (μ, α) ⟨hμ, hα⟩).continuousOn).mono (fun x hx => ⟨(hI_sub_Eoo x hx).1.le, (hI_sub_Eoo x hx).2.le⟩)
  have hζ_diffI : ∀ μ ∈ K, ∀ α ∈ Icc (-δ1) δ1, ∀ x ∈ I, DifferentiableAt ℝ (ζ μ α) x := fun μ hμ α hα x hx =>
    ((hζ_jet.1 (μ, α) ⟨hμ, hα⟩).contDiffAt
      (Icc_mem_nhds (hI_sub_Eoo x hx).1 (hI_sub_Eoo x hx).2)).differentiableAt (by simp)
  have hζ_mvt : ∀ μ ∈ K, ∀ α ∈ Icc (-δ1) δ1, ∀ x1 ∈ I, ∀ x2 ∈ I,
      dm * |x2 - x1| ≤ |ζ μ α x2 - ζ μ α x1| := by
    intro μ hμ α hα x1 hx1 x2 hx2
    wlog hle : x1 ≤ x2 generalizing x1 x2
    · have := this x2 hx2 x1 hx1 (le_of_not_ge hle)
      rwa [abs_sub_comm x1 x2, abs_sub_comm (ζ μ α x1) (ζ μ α x2)] at this
    rcases eq_or_lt_of_le hle with rfl | hlt
    · simp
    have hcont : ContinuousOn (ζ μ α) (Icc x1 x2) := (hζ_contI μ hμ α hα).mono (Icc_subset_Icc hx1.1 hx2.2)
    have hdiff : DifferentiableOn ℝ (ζ μ α) (Ioo x1 x2) := fun y hy =>
      (hζ_diffI μ hμ α hα y ⟨hx1.1.trans hy.1.le, hy.2.le.trans hx2.2⟩).differentiableWithinAt
    obtain ⟨ξ, hξ, hEq⟩ := exists_deriv_eq_slope (ζ μ α) hlt hcont hdiff
    have hξI : ξ ∈ I := ⟨hx1.1.trans hξ.1.le, hξ.2.le.trans hx2.2⟩
    have hd := (hζ_deriv μ hμ α hα ξ hξI).1
    have hsub : 0 < x2 - x1 := sub_pos.mpr hlt
    rw [eq_div_iff hsub.ne'] at hEq
    rw [abs_of_pos hsub, abs_of_pos (by nlinarith : 0 < ζ μ α x2 - ζ μ α x1)]
    nlinarith
  have hζ_inj : ∀ μ ∈ K, ∀ α ∈ Icc (-δ1) δ1, InjOn (ζ μ α) I := fun μ hμ α hα x1 hx1 x2 hx2 heq => by
    have h1 := hζ_mvt μ hμ α hα x1 hx1 x2 hx2
    rw [heq, sub_self, abs_zero] at h1
    have h2 : |x2 - x1| ≤ 0 := by nlinarith
    linarith [abs_eq_zero.mp (le_antisymm h2 (abs_nonneg _))]
  have hex : ∀ μ ∈ K, ∀ α ∈ Icc (-δ1) δ1, ∀ z ∈ J, ∃ x ∈ Ioo (-η) η, ζ μ α x = z := by
    intro μ hμ α hα z hz
    have hmem : z ∈ Icc (ζ μ α (-η)) (ζ μ α η) :=
      ⟨(hζ_lo μ hμ α hα).le.trans hz.1, hz.2.trans (hζ_hi μ hμ α hα).le⟩
    obtain ⟨x, hxI, hxz⟩ := intermediate_value_Icc hI_lt.le (hζ_contI μ hμ α hα) hmem
    refine ⟨x, ⟨lt_of_le_of_ne hxI.1 ?_, lt_of_le_of_ne hxI.2 ?_⟩, hxz⟩
    · intro h; subst h; linarith [hζ_lo μ hμ α hα, hz.1]
    · intro h; subst h; linarith [hζ_hi μ hμ α hα, hz.2]
  classical
  let ζInv : Par → ℝ → ℝ → ℝ := fun μ α z =>
    if h : μ ∈ K ∧ α ∈ Icc (-δ1) δ1 ∧ z ∈ J then Classical.choose (hex μ h.1 α h.2.1 z h.2.2) else 0
  have hspec : ∀ μ ∈ K, ∀ α ∈ Icc (-δ1) δ1, ∀ z ∈ J,
      ζInv μ α z ∈ Ioo (-η) η ∧ ζ μ α (ζInv μ α z) = z := fun μ hμ α hα z hz => by
    dsimp only [ζInv]; rw [dite_eq_left ⟨hμ, hα, hz⟩]
    exact Classical.choose_spec (hex μ hμ α hα z hz)
  have hleft : ∀ μ ∈ K, ∀ α ∈ Icc (-δ1) δ1, ∀ x ∈ I, ζ μ α x ∈ J → ζInv μ α (ζ μ α x) = x :=
    fun μ hμ α hα x hx hzx => by
      have hs := hspec μ hμ α hα (ζ μ α x) hzx
      exact hζ_inj μ hμ α hα ⟨hs.1.1.le, hs.1.2.le⟩ hx hs.2
  -- Step 1: Joint continuity of `ζInv` on `KP × J`
  have hζInv_cont : ContinuousOn (fun w : (Par × ℝ) × ℝ => ζInv w.1.1 w.1.2 w.2) (KP ×ˢ J) := by
    intro w hw
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε' hε'
    set x0 := ζInv w.1.1 w.1.2 w.2
    have hx0 : x0 ∈ Ioo (-η) η := (hspec w.1.1 hw.1.1 w.1.2 hw.1.2 w.2 hw.2).1
    have hx0E : x0 ∈ E := ⟨(hI_sub_Eoo x0 ⟨hx0.1.le, hx0.2.le⟩).1.le, (hI_sub_Eoo x0 ⟨hx0.1.le, hx0.2.le⟩).2.le⟩
    have hζc := Metric.tendsto_nhds.mp (hζ_jet.cont (w.1, x0) ⟨hw.1, hx0E⟩) (dm * ε' / 2) (by positivity)
    rw [eventually_nhdsWithin_iff, nhds_prod_eq, Filter.eventually_prod_iff] at hζc
    obtain ⟨P1, hP1, P2, hP2, hP12⟩ := hζc
    have hU : {w' : (Par × ℝ) × ℝ | P1 w'.1 ∧ |w'.2 - w.2| < dm * ε' / 2} ∈ 𝓝 w := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod hP1 (Metric.ball_mem_nhds w.2 (by positivity))
    rw [eventually_nhdsWithin_iff]
    refine Filter.mem_of_superset hU fun w' hw' hmem => ?_
    have hζ_close : |ζ w'.1.1 w'.1.2 x0 - w.2| < dm * ε' / 2 := by
      have h1 := hP12 hw'.1 (mem_of_mem_nhds hP2) ⟨hmem.1, hx0E⟩
      dsimp only at h1
      rw [Real.dist_eq, (hspec w.1.1 hw.1.1 w.1.2 hw.1.2 w.2 hw.2).2] at h1
      exact h1
    have hx' : ζInv w'.1.1 w'.1.2 w'.2 ∈ I :=
      ⟨(hspec w'.1.1 hmem.1.1 w'.1.2 hmem.1.2 w'.2 hmem.2).1.1.le,
       (hspec w'.1.1 hmem.1.1 w'.1.2 hmem.1.2 w'.2 hmem.2).1.2.le⟩
    have hmvt := hζ_mvt w'.1.1 hmem.1.1 w'.1.2 hmem.1.2 x0 ⟨hx0.1.le, hx0.2.le⟩ (ζInv w'.1.1 w'.1.2 w'.2) hx'
    rw [(hspec w'.1.1 hmem.1.1 w'.1.2 hmem.1.2 w'.2 hmem.2).2] at hmvt
    have htri : |w'.2 - ζ w'.1.1 w'.1.2 x0| ≤ |w'.2 - w.2| + |ζ w'.1.1 w'.1.2 x0 - w.2| := by
      calc |w'.2 - ζ w'.1.1 w'.1.2 x0| = |(w'.2 - w.2) + -(ζ w'.1.1 w'.1.2 x0 - w.2)| := by ring_nf
        _ ≤ |w'.2 - w.2| + |-(ζ w'.1.1 w'.1.2 x0 - w.2)| := abs_add_le _ _
        _ = |w'.2 - w.2| + |ζ w'.1.1 w'.1.2 x0 - w.2| := by rw [abs_neg]
    rw [Real.dist_eq]
    have hw2 : |w'.2 - w.2| < dm * ε' / 2 := hw'.2
    have hlt : dm * |ζInv w'.1.1 w'.1.2 w'.2 - x0| < dm * ε' := by linarith
    exact lt_of_mul_lt_mul_left hlt hdm.le
  -- Step 2: `HasDerivWithinAt` of `ζInv` on `J`
  have hζInv_hasDeriv : ∀ p ∈ KP, ∀ z ∈ J,
      HasDerivWithinAt (ζInv p.1 p.2) ((deriv (ζ p.1 p.2) (ζInv p.1 p.2 z))⁻¹) J z := by
    intro p hp z hz
    set x := ζInv p.1 p.2 z
    have hx : x ∈ Ioo (-η) η := (hspec p.1 hp.1 p.2 hp.2 z hz).1
    have hzx : ζ p.1 p.2 x = z := (hspec p.1 hp.1 p.2 hp.2 z hz).2
    have hd_pos : 0 < deriv (ζ p.1 p.2) x := lt_of_lt_of_le hdm (hζ_deriv p.1 hp.1 p.2 hp.2 x ⟨hx.1.le, hx.2.le⟩).1
    have hdz : HasDerivAt (ζ p.1 p.2) (deriv (ζ p.1 p.2) x) x :=
      (hζ_diffI p.1 hp.1 p.2 hp.2 x ⟨hx.1.le, hx.2.le⟩).hasDerivAt
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hcont_z : ContinuousWithinAt (ζInv p.1 p.2) J z :=
      (hζInv_cont (p, z) ⟨hp, hz⟩).comp (continuousWithinAt_const.prodMk continuousWithinAt_id)
        (fun z' hz' => ⟨hp, hz'⟩)
    have htend_x : Tendsto (ζInv p.1 p.2) (𝓝[J \ {z}] z) (𝓝[≠] x) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hcont_z.mono sdiff_subset, ?_⟩
      refine eventually_nhdsWithin_of_forall fun z' hz' => ?_
      intro heq
      have h1 : z' = z := by rw [← (hspec p.1 hp.1 p.2 hp.2 z' hz'.1).2, heq, hzx]
      exact hz'.2 h1
    have hsl := (hasDerivAt_iff_tendsto_slope.mp hdz).comp htend_x
    have hinv := hsl.inv₀ hd_pos.ne'
    refine hinv.congr' ?_
    refine eventually_nhdsWithin_of_forall fun z' hz' => ?_
    simp only [Function.comp_apply, slope_def_field, inv_div]
    rw [(hspec p.1 hp.1 p.2 hp.2 z' hz'.1).2, hzx]
  -- Step 3: Bootstrap `JetFam` order 0 → 1 → 2 → 3
  have hdζ_jet5 : JetFam KP E 5 (fun p => derivWithin (ζ p.1 p.2) E) := hζ_jet.deriv hE_u
  have hinv_step : ∀ k ≤ 2, JetFam KP J k (fun p => ζInv p.1 p.2) →
      JetFam KP J (k + 1) (fun p => ζInv p.1 p.2) := by
    intro k hk hJk
    refine JetFam.of_deriv hJ_u hζInv_cont
      (fun p hp z hz => (hζInv_hasDeriv p hp z hz).differentiableWithinAt) ?_
    have hcomp1 : JetFam KP J k (fun p z => derivWithin (ζ p.1 p.2) E (ζInv p.1 p.2 z)) :=
      JetFam.comp_right hE_lt hJ_lt k (hdζ_jet5.mono_order (by omega)) hJk
        (fun p hp z hz => hI_sub_Eoo _ ⟨(hspec p.1 hp.1 p.2 hp.2 z hz).1.1.le,
          (hspec p.1 hp.1 p.2 hp.2 z hz).1.2.le⟩)
    have hW : IsOpen {v : Fin 1 → ℝ | 0 < v 0} := isOpen_lt continuous_const (continuous_apply 0)
    have hΘ : ContDiffOn ℝ k (fun v : Fin 1 → ℝ => (v 0)⁻¹) {v : Fin 1 → ℝ | 0 < v 0} :=
      ((contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).contDiffOn).inv (fun v hv => ne_of_gt hv)
    let φ1 : Fin 1 → (Par × ℝ) → ℝ → ℝ := fun _ p z => derivWithin (ζ p.1 p.2) E (ζInv p.1 p.2 z)
    have hcomp2 : JetFam KP J k (fun p z => (derivWithin (ζ p.1 p.2) E (ζInv p.1 p.2 z))⁻¹) :=
      JetFam.comp hJ_u k hW hΘ (φ := φ1) (fun _ => hcomp1) (fun p hp z hz => by
          have hx := (hspec p.1 hp.1 p.2 hp.2 z hz).1
          change 0 < derivWithin (ζ p.1 p.2) E (ζInv p.1 p.2 z)
          rw [derivWithin_of_mem_nhds (Icc_mem_nhds (hI_sub_Eoo _ ⟨hx.1.le, hx.2.le⟩).1
            (hI_sub_Eoo _ ⟨hx.1.le, hx.2.le⟩).2)]
          exact lt_of_lt_of_le hdm (hζ_deriv p.1 hp.1 p.2 hp.2 _ ⟨hx.1.le, hx.2.le⟩).1)
    refine hcomp2.congr fun p hp z hz => ?_
    have hx := (hspec p.1 hp.1 p.2 hp.2 z hz).1
    dsimp only [E]
    rw [(hζInv_hasDeriv p hp z hz).derivWithin (hJ_u z hz),
      derivWithin_of_mem_nhds (Icc_mem_nhds (hI_sub_Eoo _ ⟨hx.1.le, hx.2.le⟩).1
        (hI_sub_Eoo _ ⟨hx.1.le, hx.2.le⟩).2)]
  have hJ0 : JetFam KP J 0 (fun p => ζInv p.1 p.2) := by
    refine ⟨fun p hp => contDiffOn_zero.mpr (hζInv_cont.comp (continuousOn_const.prodMk continuousOn_id)
      (fun z hz => ⟨hp, hz⟩)), fun j hj => ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0; simpa only [iteratedDerivWithin_zero] using hζInv_cont
  have hJ3 := hinv_step 2 le_rfl (hinv_step 1 (by omega) (hinv_step 0 (by omega) hJ0))
  exact ⟨ζInv, hspec, hleft, hJ3⟩

/-! ### Section 3: `C^3` `JetFam` regularity of `pcForcing2X` and `exists_pc_mu2_B1hat` -/

/-- `weberFlowA` as a smooth function of `(q, s) : Fin 2 → ℝ`. -/
private lemma weberFlowA_contDiff_fin2 {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x : Fin 2 → ℝ => weberFlowA (x 0) (x 1)) := by
  unfold weberFlowA
  have h0 : ContDiff ℝ n (fun x : Fin 2 → ℝ => x 0) := contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0
  have h1 : ContDiff ℝ n (fun x : Fin 2 → ℝ => x 1) := contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1
  exact weberF1_contDiff.comp (h0.mul (h1.pow 2))

/-- `weberFlowB` as a smooth function of `(q, s) : Fin 2 → ℝ`. -/
private lemma weberFlowB_contDiff_fin2 {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x : Fin 2 → ℝ => weberFlowB (x 0) (x 1)) := by
  unfold weberFlowB
  have h0 : ContDiff ℝ n (fun x : Fin 2 → ℝ => x 0) := contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0
  have h1 : ContDiff ℝ n (fun x : Fin 2 → ℝ => x 1) := contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1
  exact h1.mul (weberF2_contDiff.comp (h0.mul (h1.pow 2)))

/-- Positivity of `pcP0` on `Icc (-2*η - ε/2) (2*η + ε/2)` (independent of `A`). -/
lemma pcP0_pos_on {Par : Type*} [TopologicalSpace Par] (F : SymbolFamily Par)
    {K : Set Par} {η ε : ℝ} (hε : 0 < ε) (hH : HypOn F K) (uc : Par → ℝ)
    (huc_eps : ∀ μ ∈ K, 0 < uc μ - 2 * η - ε ∧ uc μ + 2 * η + ε < F.L) :
    ∀ μ ∈ K, ∀ x ∈ Icc (-2 * η - ε / 2) (2 * η + ε / 2), 0 < pcP0 F uc μ x := by
  obtain ⟨g, hHg⟩ := hH
  intro μ hμ x hx
  have h1 : 0 < uc μ + x := by linarith [(huc_eps μ hμ).1, hx.1]
  have h2 : 0 < F.L - (uc μ + x) := by linarith [(huc_eps μ hμ).2, hx.2]
  have hg : 0 < F.G 0 μ (uc μ + x) :=
    lt_of_lt_of_le (hHg μ hμ).gstar_pos ((hHg μ hμ).G0_lb _ ⟨h1.le, by linarith⟩)
  exact Real.sqrt_pos.mpr (by unfold E0; positivity)

set_option maxHeartbeats 400000 in
/-- `pcV0bar` and `pcG0` are `C^5` `JetFam` on `Icc (-2*η) (2*η)` whenever `μ₀ * dp^2 ≤ 1`. -/
lemma pcV0bar_pcG0_jetFam {Par : Type*} [TopologicalSpace Par] (F : SymbolFamily Par)
    {K : Set Par} {δ1 η ε dm dp Cmu1 : ℝ} (hη : 0 < η) (hε : 0 < ε) (hdm : 0 < dm)
    (hH : HypOn F K) (hR : PrincipalReg F K 6) (uc : Par → ℝ) (huc_cont : ContinuousOn uc K)
    (huc_eps : ∀ μ ∈ K, 0 < uc μ - 2 * η - ε ∧ uc μ + 2 * η + ε < F.L)
    {ζ : Par → ℝ → ℝ → ℝ} {mu0 : Par → ℝ → ℝ}
    (hζ_jet : JetFam (K ×ˢ Icc (-δ1) δ1) (Icc (-2 * η - ε) (2 * η + ε)) 6 (fun p => ζ p.1 p.2))
    (hζ_deriv : ∀ μ ∈ K, ∀ α ∈ Icc (-δ1) δ1, ∀ x ∈ Icc (-2 * η) (2 * η),
      dm ≤ deriv (ζ μ α) x ∧ deriv (ζ μ α) x ≤ dp)
    (hmu0_cont : ContinuousOn (fun p : Par × ℝ => mu0 p.1 p.2) (K ×ˢ Icc (-δ1) δ1))
    (hmu0_bd : ∀ μ ∈ K, ∀ α ∈ Icc (-δ1) δ1, mu0 μ α ≤ Cmu1)
    (hCmu1 : Cmu1 * dp ^ 2 ≤ 1) :
    let KP1 := K ×ˢ Icc (-δ1) δ1
    let I2 := Icc (-2 * η) (2 * η)
    JetFam KP1 I2 5 (fun p => pcV0bar (pcP0 F uc p.1) (ζ p.1 p.2) (mu0 p.1 p.2)) ∧
    JetFam KP1 I2 5 (fun p => pcG0 (pcP0 F uc p.1) (ζ p.1 p.2) (mu0 p.1 p.2)) ∧
    (∀ μ ∈ K, ∀ α ∈ Icc (-δ1) δ1, ∀ x ∈ I2, 0 < pcV0bar (pcP0 F uc μ) (ζ μ α) (mu0 μ α) x) := by
  set KP1 := K ×ˢ Icc (-δ1) δ1
  set I2 := Icc (-2 * η) (2 * η)
  set I2e := Icc (-2 * η - ε / 2) (2 * η + ε / 2)
  set E := Icc (-2 * η - ε) (2 * η + ε)
  have hI2_lt : -2 * η < 2 * η := by linarith
  have hI2e_lt : -2 * η - ε / 2 < 2 * η + ε / 2 := by linarith
  have hE_lt : -2 * η - ε < 2 * η + ε := by linarith
  have hI2_u : UniqueDiffOn ℝ I2 := uniqueDiffOn_Icc hI2_lt
  have hP0_pos := pcP0_pos_on F hε hH uc huc_eps
  have hP0_J5 : JetFam KP1 I2 5 (fun p => pcP0 F uc p.1) := by
    -- Reuse `pcP0` JetFam construction on `I2` directly
    have hmem : ∀ μ ∈ K, ∀ x ∈ I2, uc μ + x ∈ Ioo 0 F.L := fun μ hμ x hx =>
      ⟨by linarith [(huc_eps μ hμ).1, hx.1], by linarith [(huc_eps μ hμ).2, hx.2]⟩
    have hG0_J : JetFam KP1 I2 5 (fun p x => F.G 0 p.1 (uc p.1 + x)) :=
      JetFam.shift_uc F.L_pos hI2_lt 5 huc_cont
        ⟨fun μ hμ => (hR.1.1 μ hμ).of_le (by norm_num), fun j hj => hR.1.2 j (by omega)⟩ hmem
    have huc_J : JetFam KP1 I2 5 (fun p x => uc p.1 + x) :=
      ((JetFam.const hI2_u (huc_cont.comp (continuousOn_fst (s := KP1)) (fun p hp => hp.1)) 5).add hI2_u (JetFam.id hI2_u 5)).congr
        fun _ _ _ _ => rfl
    have hLsub_J : JetFam KP1 I2 5 (fun p x => F.L - (uc p.1 + x)) :=
      ((JetFam.const hI2_u continuousOn_const 5 (c := fun _ => F.L)).sub hI2_u huc_J).congr fun _ _ _ _ => rfl
    have hE0_J : JetFam KP1 I2 5 (fun p x => E0 F.L (F.G 0 p.1) (uc p.1 + x)) :=
      ((huc_J.mul hI2_u 5 hLsub_J).mul hI2_u 5 hG0_J).congr fun _ _ _ _ => by unfold E0; ring
    have hW : IsOpen {v : Fin 1 → ℝ | 0 < v 0} := isOpen_lt continuous_const (continuous_apply 0)
    have hΘ : ContDiffOn ℝ 5 (fun v : Fin 1 → ℝ => Real.sqrt (v 0)) {v : Fin 1 → ℝ | 0 < v 0} :=
      ((contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).contDiffOn).sqrt (fun v hv => ne_of_gt hv)
    let φE0 : Fin 1 → (Par × ℝ) → ℝ → ℝ := fun _ p x => E0 F.L (F.G 0 p.1) (uc p.1 + x)
    refine (JetFam.comp hI2_u 5 hW hΘ (φ := φE0) (fun _ => hE0_J) (fun p hp x hx => ?_)).congr fun _ _ _ _ => rfl
    have hp0 := hP0_pos p.1 hp.1 x ⟨by linarith [hx.1, hε], by linarith [hx.2, hε]⟩
    exact Real.sqrt_pos.mp hp0
  have hζ_J5 : JetFam KP1 I2 5 (fun p => ζ p.1 p.2) :=
    (hζ_jet.mono_order (by omega)).restrict (uniqueDiffOn_Icc hE_lt) hI2_u
      (Icc_subset_Icc (by linarith) (by linarith))
  have hζ1_J5 : JetFam KP1 I2 5 (fun p x => deriv (ζ p.1 p.2) x) := by
    have h := JetFam.iterate_deriv_interior hE_lt hI2_lt (by linarith) (by linarith) 1 hζ_jet
    exact h.congr fun _ _ _ _ => by simp
  have hμ0_J5 : JetFam KP1 I2 5 (fun p _ => mu0 p.1 p.2) := JetFam.const hI2_u hmu0_cont 5
  have hq_J5 : JetFam KP1 I2 5 (fun p x => ζ p.1 p.2 x ^ 2 / 4 - mu0 p.1 p.2) := by
    have hsq := hζ_J5.mul hI2_u 5 hζ_J5
    have hdiv := hsq.mul hI2_u 5 (JetFam.const hI2_u continuousOn_const 5 (c := fun _ => (1 / 4 : ℝ)))
    exact (hdiv.sub hI2_u hμ0_J5).congr fun _ _ _ _ => by ring
  have harg_J5 : JetFam KP1 I2 5 (fun p x => (ζ p.1 p.2 x ^ 2 / 4 - mu0 p.1 p.2) * deriv (ζ p.1 p.2) x ^ 2) :=
    (hq_J5.mul hI2_u 5 (hζ1_J5.mul hI2_u 5 hζ1_J5)).congr fun _ _ _ _ => by ring
  let φarg : Fin 1 → (Par × ℝ) → ℝ → ℝ := fun _ p x => (ζ p.1 p.2 x ^ 2 / 4 - mu0 p.1 p.2) * deriv (ζ p.1 p.2) x ^ 2
  have hF2_J5 : JetFam KP1 I2 5 (fun p x => weberF2 ((ζ p.1 p.2 x ^ 2 / 4 - mu0 p.1 p.2) * deriv (ζ p.1 p.2) x ^ 2)) :=
    (JetFam.comp hI2_u 5 isOpen_univ (weberF2_contDiff.comp (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0)).contDiffOn
      (φ := φarg) (fun _ => harg_J5) (fun _ _ _ _ => mem_univ _)).congr fun _ _ _ _ => rfl
  have hV0_J5 : JetFam KP1 I2 5 (fun p => pcV0bar (pcP0 F uc p.1) (ζ p.1 p.2) (mu0 p.1 p.2)) :=
    ((hP0_J5.mul hI2_u 5 hζ1_J5).mul hI2_u 5 hF2_J5).congr fun _ _ _ _ => by unfold pcV0bar weberFlowB; ring
  have hV0_pos : ∀ μ ∈ K, ∀ α ∈ Icc (-δ1) δ1, ∀ x ∈ I2,
      0 < pcV0bar (pcP0 F uc μ) (ζ μ α) (mu0 μ α) x := by
    intro μ hμ α hα x hx
    have hp0 := hP0_pos μ hμ x ⟨by linarith [hx.1, hε], by linarith [hx.2, hε]⟩
    have hd := hζ_deriv μ hμ α hα x hx
    have hge := pcV0bar_ge_of_bounds (μ0 := mu0 μ α) hp0 hdm le_rfl hd.1 hd.2 (by nlinarith [hmu0_bd μ hμ α hα, sq_nonneg dp])
    have hsin : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.pi_gt_three])
    exact lt_of_lt_of_le (by positivity) hge
  have hW : IsOpen {v : Fin 1 → ℝ | 0 < v 0} := isOpen_lt continuous_const (continuous_apply 0)
  have hΘ_g0 : ContDiffOn ℝ 5 (fun v : Fin 1 → ℝ => (Real.sqrt (v 0))⁻¹) {v : Fin 1 → ℝ | 0 < v 0} :=
    (((contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).contDiffOn).sqrt (fun v hv => ne_of_gt hv)).inv
      (fun v hv => (Real.sqrt_pos.mpr hv).ne')
  let φV0 : Fin 1 → (Par × ℝ) → ℝ → ℝ := fun _ p x => pcV0bar (pcP0 F uc p.1) (ζ p.1 p.2) (mu0 p.1 p.2) x
  have hG0_J5 : JetFam KP1 I2 5 (fun p => pcG0 (pcP0 F uc p.1) (ζ p.1 p.2) (mu0 p.1 p.2)) :=
    (JetFam.comp hI2_u 5 hW hΘ_g0 (φ := φV0) (fun _ => hV0_J5)
      (fun p hp x hx => hV0_pos p.1 hp.1 p.2 hp.2 x hx)).congr fun _ _ _ _ => by
        dsimp only [φV0]; unfold pcG0; rw [one_div, Real.sqrt_inv]
  exact ⟨hV0_J5, hG0_J5, hV0_pos⟩

/-- **Regularity extracted from `(E_K)` with `K = 1`** (`regBudget 1 = 18 ≤ r`): `G_0, B_0 ∈ C^13` and `G_2, B_2 ∈ C^8`. -/
theorem EK.one_reg {Par : Type*} [TopologicalSpace Par] {F : SymbolFamily Par} {K : Set Par} {r : ℕ}
    (hEK : EK F K 1 r) :
    PrincipalReg F K 13 ∧ (JetReg (F.G 2) K F.L 8 ∧ JetReg (F.B 2) K F.L 8) := by
  have hb := hEK.budget
  simp [regBudget] at hb
  refine ⟨principalReg_mono (hEK.reg 0 (by norm_num)) (by omega), ?_⟩
  have h1 := hEK.reg 1 (by norm_num)
  exact ⟨FormalResearch.JacobiEigenvectors.TheoremA.jetReg_mono (by omega) h1.1, FormalResearch.JacobiEigenvectors.TheoremA.jetReg_mono (by omega) h1.2⟩

/-- `pcForcing2X` is a `C^3` `JetFam` on `Icc (-η) η` under `SoftPCCoordC6Data` + `EK F K 1 r`. -/
lemma pcForcing2X_jetFam {Par : Type*} [TopologicalSpace Par] (F : SymbolFamily Par)
    {K : Set Par} {η : ℝ} (hη : 0 < η) (hH : HypOn F K) {r : ℕ} (hEK : EK F K 1 r) (uc : Par → ℝ)
    (huc_cont : ContinuousOn uc K) (D : SoftPCCoordC6Data F K η uc)
    {δ1 Cmu1 : ℝ} (hδ1_le : δ1 ≤ D.δ0)
    (hmu0_bd : ∀ μ ∈ K, ∀ α ∈ Icc (-δ1) δ1, D.mu0 μ α ≤ Cmu1)
    (hCmu1 : Cmu1 * D.dp ^ 2 ≤ 1) :
    JetFam (K ×ˢ Icc (-δ1) δ1) (Icc (-η) η) 3
      (fun p => pcForcing2X (pcP0 F uc p.1) (pcP2 F uc p.1) (pcQ2 F uc p.1) (D.zeta p.1 p.2) (D.mu0 p.1 p.2)) := by
  set KP1 := K ×ˢ Icc (-δ1) δ1
  set I := Icc (-η) η
  set I2 := Icc (-2 * η) (2 * η)
  set E := Icc (-2 * η - D.ε) (2 * η + D.ε)
  have hε := D.hε
  have hI_lt : -η < η := by linarith
  have hI2_lt : -2 * η < 2 * η := by linarith
  have hE_lt : -2 * η - D.ε < 2 * η + D.ε := by linarith
  have hI_u : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hI_lt
  have hI2_u : UniqueDiffOn ℝ I2 := uniqueDiffOn_Icc hI2_lt
  have hR6 : PrincipalReg F K 6 := principalReg_mono (EK.one_reg hEK).1 (by norm_num)
  have hsubKP : KP1 ⊆ K ×ˢ Icc (-D.δ0) D.δ0 := prod_mono Subset.rfl (Icc_subset_Icc (by linarith) hδ1_le)
  have hζ_jet1 : JetFam KP1 E 6 (fun p => D.zeta p.1 p.2) := D.zeta_jet.mono_set hsubKP
  have hμ0_cont1 : ContinuousOn (fun p : Par × ℝ => D.mu0 p.1 p.2) KP1 := D.mu0_cont.mono hsubKP
  have hζ_d1 : ∀ μ ∈ K, ∀ α ∈ Icc (-δ1) δ1, ∀ x ∈ I2, D.dm ≤ deriv (D.zeta μ α) x ∧ deriv (D.zeta μ α) x ≤ D.dp :=
    fun μ hμ α hα x hx => D.zeta_deriv μ hμ α (abs_le.mpr ⟨by linarith [hα.1], hα.2.trans hδ1_le⟩) x
      (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩)
  obtain ⟨hV0_J5, hG0_J5, hV0_pos⟩ :=
    pcV0bar_pcG0_jetFam F hη D.hε D.hdm hH hR6 uc huc_cont D.uc_eps hζ_jet1 hζ_d1 hμ0_cont1 hmu0_bd hCmu1
  -- `P0`, `P0'`, `P0''` on `I` at order 3
  have hP0_pos := pcP0_pos_on F D.hε hH uc D.uc_eps
  have hP0_J5 : JetFam KP1 I2 5 (fun p => pcP0 F uc p.1) := by
    have hmem : ∀ μ ∈ K, ∀ x ∈ I2, uc μ + x ∈ Ioo 0 F.L := fun μ hμ x hx =>
      ⟨by linarith [(D.uc_eps μ hμ).1, hx.1], by linarith [(D.uc_eps μ hμ).2, hx.2]⟩
    have hG0s : JetFam KP1 I2 5 (fun p x => F.G 0 p.1 (uc p.1 + x)) :=
      JetFam.shift_uc F.L_pos hI2_lt 5 huc_cont
        ⟨fun μ hμ => (hR6.1.1 μ hμ).of_le (by norm_num), fun j hj => hR6.1.2 j (by omega)⟩ hmem
    have huc_J : JetFam KP1 I2 5 (fun p x => uc p.1 + x) :=
      ((JetFam.const hI2_u (huc_cont.comp (continuousOn_fst (s := KP1)) (fun p hp => hp.1)) 5).add hI2_u (JetFam.id hI2_u 5)).congr
        fun _ _ _ _ => rfl
    have hLsub_J := (JetFam.const hI2_u continuousOn_const 5 (c := fun _ => F.L)).sub hI2_u huc_J
    have hE0_J : JetFam KP1 I2 5 (fun p x => E0 F.L (F.G 0 p.1) (uc p.1 + x)) :=
      ((huc_J.mul hI2_u 5 hLsub_J).mul hI2_u 5 hG0s).congr fun _ _ _ _ => by unfold E0; ring
    have hW : IsOpen {v : Fin 1 → ℝ | 0 < v 0} := isOpen_lt continuous_const (continuous_apply 0)
    have hΘ : ContDiffOn ℝ 5 (fun v : Fin 1 → ℝ => Real.sqrt (v 0)) {v : Fin 1 → ℝ | 0 < v 0} :=
      ((contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).contDiffOn).sqrt (fun v hv => ne_of_gt hv)
    let φE0 : Fin 1 → (Par × ℝ) → ℝ → ℝ := fun _ p x => E0 F.L (F.G 0 p.1) (uc p.1 + x)
    exact (JetFam.comp hI2_u 5 hW hΘ (φ := φE0) (fun _ => hE0_J)
      (fun p hp x hx => Real.sqrt_pos.mp (hP0_pos p.1 hp.1 x ⟨by linarith [hx.1], by linarith [hx.2]⟩))).congr
      fun _ _ _ _ => rfl
  have hP0_0 : JetFam KP1 I 3 (fun p => pcP0 F uc p.1) :=
    (hP0_J5.mono_order (by omega)).restrict hI2_u hI_u (Icc_subset_Icc (by linarith) (by linarith))
  have hP0_1 : JetFam KP1 I 3 (fun p x => deriv (pcP0 F uc p.1) x) :=
    (JetFam.iterate_deriv_interior hI2_lt hI_lt (by linarith) (by linarith) 1 (hP0_J5.mono_order (by omega))).congr
      fun _ _ _ _ => by simp
  have hP0_2 : JetFam KP1 I 3 (fun p x => deriv^[2] (pcP0 F uc p.1) x) :=
    JetFam.iterate_deriv_interior hI2_lt hI_lt (by linarith) (by linarith) 2 hP0_J5
  -- `P2`, `Q2` on `I` at order 3 from `hEK.reg 1`
  have hmemI : ∀ μ ∈ K, ∀ x ∈ I, uc μ + x ∈ Ioo 0 F.L := fun μ hμ x hx =>
    ⟨by linarith [(D.uc_eps μ hμ).1, hx.1], by linarith [(D.uc_eps μ hμ).2, hx.2]⟩
  have hG2_J3 : JetFam KP1 I 3 (fun p x => F.G 2 p.1 (uc p.1 + x)) :=
    JetFam.shift_uc F.L_pos hI_lt 3 huc_cont
      ⟨fun μ hμ => ((EK.one_reg hEK).2.1.1 μ hμ).of_le (by norm_num),
       fun j hj => (EK.one_reg hEK).2.1.2 j (by omega)⟩ hmemI
  have hB2_J3 : JetFam KP1 I 3 (fun p x => F.B 2 p.1 (uc p.1 + x)) :=
    JetFam.shift_uc F.L_pos hI_lt 3 huc_cont
      ⟨fun μ hμ => ((EK.one_reg hEK).2.2.1 μ hμ).of_le (by norm_num),
       fun j hj => (EK.one_reg hEK).2.2.2 j (by omega)⟩ hmemI
  have hQ2_J3 : JetFam KP1 I 3 (fun p => pcQ2 F uc p.1) := hB2_J3.neg
  have hP2_J3 : JetFam KP1 I 3 (fun p => pcP2 F uc p.1) := by
    have huc_J := (JetFam.const hI_u (huc_cont.comp (continuousOn_fst (s := KP1)) (fun p hp => hp.1)) 3).add hI_u (JetFam.id hI_u 3)
    have hLsub_J := (JetFam.const hI_u continuousOn_const 3 (c := fun _ => F.L)).sub hI_u huc_J
    have hnum := (huc_J.mul hI_u 3 hLsub_J).mul hI_u 3 hG2_J3
    have hW : IsOpen {v : Fin 1 → ℝ | 0 < v 0} := isOpen_lt continuous_const (continuous_apply 0)
    have hΘ : ContDiffOn ℝ 3 (fun v : Fin 1 → ℝ => (2 * v 0)⁻¹) {v : Fin 1 → ℝ | 0 < v 0} :=
      (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0)).contDiffOn.inv (fun v hv => by
        change 0 < v 0 at hv; linarith)
    let φP0 : Fin 1 → (Par × ℝ) → ℝ → ℝ := fun _ p x => pcP0 F uc p.1 x
    have hinv := JetFam.comp hI_u 3 hW hΘ (φ := φP0) (fun _ => hP0_0)
      (fun p hp x hx => hP0_pos p.1 hp.1 x ⟨by linarith [hx.1, hε], by linarith [hx.2, hε]⟩)
    exact (hnum.mul hI_u 3 hinv).congr fun _ _ _ _ => by dsimp only [φP0, Function.comp_apply]; unfold pcP2; ring
  -- `G0`, `G0'`, `G0''` on `I` at order 3
  have hG0_0 : JetFam KP1 I 3 (fun p => pcG0 (pcP0 F uc p.1) (D.zeta p.1 p.2) (D.mu0 p.1 p.2)) :=
    (hG0_J5.mono_order (by omega)).restrict hI2_u hI_u (Icc_subset_Icc (by linarith) (by linarith))
  have hG0_1 : JetFam KP1 I 3 (fun p x => deriv (pcG0 (pcP0 F uc p.1) (D.zeta p.1 p.2) (D.mu0 p.1 p.2)) x) :=
    (JetFam.iterate_deriv_interior hI2_lt hI_lt (by linarith) (by linarith) 1 (hG0_J5.mono_order (by omega))).congr
      fun _ _ _ _ => by simp
  have hG0_2 : JetFam KP1 I 3 (fun p x => deriv^[2] (pcG0 (pcP0 F uc p.1) (D.zeta p.1 p.2) (D.mu0 p.1 p.2)) x) :=
    JetFam.iterate_deriv_interior hI2_lt hI_lt (by linarith) (by linarith) 2 hG0_J5
  -- `ζ`, `ζ'`, `ζ''`, `ζ'''` and `q` on `I` at order 3
  have hζ_0 : JetFam KP1 I 3 (fun p => D.zeta p.1 p.2) :=
    (hζ_jet1.mono_order (by omega)).restrict (uniqueDiffOn_Icc hE_lt) hI_u (Icc_subset_Icc (by linarith) (by linarith))
  have hζ_1 : JetFam KP1 I 3 (fun p x => deriv (D.zeta p.1 p.2) x) :=
    (JetFam.iterate_deriv_interior hE_lt hI_lt (by linarith) (by linarith) 1 (hζ_jet1.mono_order (by omega))).congr
      fun _ _ _ _ => by simp
  have hζ_2 : JetFam KP1 I 3 (fun p x => deriv^[2] (D.zeta p.1 p.2) x) :=
    JetFam.iterate_deriv_interior hE_lt hI_lt (by linarith) (by linarith) 2 (hζ_jet1.mono_order (by omega))
  have hζ_3 : JetFam KP1 I 3 (fun p x => deriv^[3] (D.zeta p.1 p.2) x) :=
    JetFam.iterate_deriv_interior hE_lt hI_lt (by linarith) (by linarith) 3 hζ_jet1
  have hq_J3 : JetFam KP1 I 3 (fun p x => D.zeta p.1 p.2 x ^ 2 / 4 - D.mu0 p.1 p.2) :=
    (((hζ_0.mul hI_u 3 hζ_0).mul hI_u 3 (JetFam.const hI_u continuousOn_const 3 (c := fun _ => (1 / 4 : ℝ)))).sub hI_u
      (JetFam.const hI_u hμ0_cont1 3)).congr fun _ _ _ _ => by ring
  -- `weberFlowA`, `weberFlowB`, `pcFlowU1`, `pcFlowU1'`, `pcFlowU2Zero` on `I` at order 3
  let φ2 : Fin 2 → (Par × ℝ) → ℝ → ℝ := ![fun p x => D.zeta p.1 p.2 x ^ 2 / 4 - D.mu0 p.1 p.2, fun p x => deriv (D.zeta p.1 p.2) x]
  have hφ2 : ∀ i : Fin 2, JetFam KP1 I 3 (φ2 i) := fun i => by fin_cases i; exacts [hq_J3, hζ_1]
  let φ3 : Fin 3 → (Par × ℝ) → ℝ → ℝ :=
    ![fun p x => D.zeta p.1 p.2 x ^ 2 / 4 - D.mu0 p.1 p.2, fun p x => D.zeta p.1 p.2 x, fun p x => deriv (D.zeta p.1 p.2) x]
  have hφ3 : ∀ i : Fin 3, JetFam KP1 I 3 (φ3 i) := fun i => by fin_cases i; exacts [hq_J3, hζ_0, hζ_1]
  have hA_J3 : JetFam KP1 I 3 (fun p x => weberFlowA (D.zeta p.1 p.2 x ^ 2 / 4 - D.mu0 p.1 p.2) (deriv (D.zeta p.1 p.2) x)) :=
    (JetFam.comp hI_u 3 isOpen_univ weberFlowA_contDiff_fin2.contDiffOn hφ2 (fun _ _ _ _ => mem_univ _)).congr
      fun _ _ _ _ => rfl
  have hB_J3 : JetFam KP1 I 3 (fun p x => weberFlowB (D.zeta p.1 p.2 x ^ 2 / 4 - D.mu0 p.1 p.2) (deriv (D.zeta p.1 p.2) x)) :=
    (JetFam.comp hI_u 3 isOpen_univ weberFlowB_contDiff_fin2.contDiffOn hφ2 (fun _ _ _ _ => mem_univ _)).congr
      fun _ _ _ _ => rfl
  have hU1_J3 : JetFam KP1 I 3 (fun p x => pcFlowU1 (D.zeta p.1 p.2 x ^ 2 / 4 - D.mu0 p.1 p.2) (D.zeta p.1 p.2 x) (deriv (D.zeta p.1 p.2) x)) :=
    (JetFam.comp hI_u 3 isOpen_univ pcFlowU1_contDiff.contDiffOn hφ3 (fun _ _ _ _ => mem_univ _)).congr
      fun _ _ _ _ => rfl
  have hU1'_J3 : JetFam KP1 I 3 (fun p x => pcFlowU1' (D.zeta p.1 p.2 x ^ 2 / 4 - D.mu0 p.1 p.2) (D.zeta p.1 p.2 x) (deriv (D.zeta p.1 p.2) x)) :=
    (JetFam.comp hI_u 3 isOpen_univ pcFlowU1'_contDiff.contDiffOn hφ3 (fun _ _ _ _ => mem_univ _)).congr
      fun _ _ _ _ => rfl
  have hU2_J3 : JetFam KP1 I 3 (fun p x => pcFlowU2Zero (D.zeta p.1 p.2 x ^ 2 / 4 - D.mu0 p.1 p.2) (D.zeta p.1 p.2 x) (deriv (D.zeta p.1 p.2) x)) :=
    (JetFam.comp hI_u 3 isOpen_univ pcFlowU2Zero_contDiff.contDiffOn hφ3 (fun _ _ _ _ => mem_univ _)).congr
      fun _ _ _ _ => rfl
  have hC1_J3 : JetFam KP1 I 3 (fun p x => pcPiPCoeff1 (D.zeta p.1 p.2 x ^ 2 / 4 - D.mu0 p.1 p.2)
      (D.zeta p.1 p.2 x) (deriv (D.zeta p.1 p.2) x) (deriv^[2] (D.zeta p.1 p.2) x)) := by
    have h1 := ((JetFam.const hI_u continuousOn_const 3 (c := fun _ => (1 / 2 : ℝ))).mul hI_u 3 hζ_2).mul hI_u 3
      (hq_J3.mul hI_u 3 hB_J3)
    exact (h1.add hI_u hU1_J3).congr fun _ _ _ _ => by unfold pcPiPCoeff1; ring
  have hC2_J3 : JetFam KP1 I 3 (fun p x => pcPiPCoeff2Zero (D.zeta p.1 p.2 x ^ 2 / 4 - D.mu0 p.1 p.2)
      (D.zeta p.1 p.2 x) (deriv (D.zeta p.1 p.2) x) (deriv^[2] (D.zeta p.1 p.2) x) (deriv^[3] (D.zeta p.1 p.2) x)) := by
    have t1 := ((JetFam.const hI_u continuousOn_const 3 (c := fun _ => (1 / 6 : ℝ))).mul hI_u 3 hζ_3).mul hI_u 3
      (hq_J3.mul hI_u 3 hB_J3)
    have t2 := ((JetFam.const hI_u continuousOn_const 3 (c := fun _ => (1 / 8 : ℝ))).mul hI_u 3
      (hζ_2.mul hI_u 3 hζ_2)).mul hI_u 3 (hq_J3.mul hI_u 3 hA_J3)
    have t3 := ((JetFam.const hI_u continuousOn_const 3 (c := fun _ => (1 / 2 : ℝ))).mul hI_u 3 hζ_2).mul hI_u 3 hU1'_J3
    exact (((t1.add hI_u t2).add hI_u t3).add hI_u hU2_J3).congr fun _ _ _ _ => by unfold pcPiPCoeff2Zero; ring
  -- Assemble `pcDefectA2ZeroAt`
  have hA2_J3 : JetFam KP1 I 3 (fun p => pcDefectA2ZeroAt (pcP0 F uc p.1) (pcP2 F uc p.1) (pcQ2 F uc p.1)
      (D.zeta p.1 p.2) (D.mu0 p.1 p.2)) := by
    have hP0G0 := hP0_0.mul hI_u 3 hG0_0
    have hpg1 := ((JetFam.const hI_u continuousOn_const 3 (c := fun _ => (1 / 2 : ℝ))).mul hI_u 3
      (hP0_1.mul hI_u 3 hG0_0)).add hI_u (hP0_0.mul hI_u 3 hG0_1)
    have hpg2_1 := (JetFam.const hI_u continuousOn_const 3 (c := fun _ => (1 / 8 : ℝ))).mul hI_u 3
      (hP0_2.mul hI_u 3 hG0_0)
    have hpg2_2 := hP2_J3.mul hI_u 3 hG0_0
    have hpg2_3 := (JetFam.const hI_u continuousOn_const 3 (c := fun _ => (1 / 2 : ℝ))).mul hI_u 3
      (hP0_1.mul hI_u 3 hG0_1)
    have hpg2_4 := (JetFam.const hI_u continuousOn_const 3 (c := fun _ => (1 / 2 : ℝ))).mul hI_u 3
      (hP0_0.mul hI_u 3 hG0_2)
    have hpg2 := ((hpg2_1.add hI_u hpg2_2).add hI_u hpg2_3).add hI_u hpg2_4
    have hsum := ((hP0G0.mul hI_u 3 hC2_J3).add hI_u (hpg1.mul hI_u 3 hC1_J3)).add hI_u (hpg2.mul hI_u 3 hA_J3)
    have h2 := (JetFam.const hI_u continuousOn_const 3 (c := fun _ => (2 : ℝ))).mul hI_u 3 hsum
    exact (h2.sub hI_u (hQ2_J3.mul hI_u 3 hG0_0)).congr fun _ _ _ _ => by unfold pcDefectA2ZeroAt pcDefectA2Zero; ring
  -- Divide by `ζ' * √(pcV0bar)` and multiply by `-2`
  have hV0_J3 : JetFam KP1 I 3 (fun p => pcV0bar (pcP0 F uc p.1) (D.zeta p.1 p.2) (D.mu0 p.1 p.2)) :=
    (hV0_J5.mono_order (by omega)).restrict hI2_u hI_u (Icc_subset_Icc (by linarith) (by linarith))
  have hW : IsOpen {v : Fin 2 → ℝ | 0 < v 0 ∧ 0 < v 1} :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter (isOpen_lt continuous_const (continuous_apply 1))
  have hΘ_den : ContDiffOn ℝ 3 (fun v : Fin 2 → ℝ => -2 / (v 0 * Real.sqrt (v 1))) {v : Fin 2 → ℝ | 0 < v 0 ∧ 0 < v 1} :=
    contDiffOn_const.div
      (((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0).contDiffOn).mul
        (((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1).contDiffOn).sqrt (fun v hv => ne_of_gt hv.2)))
      (fun v hv => mul_ne_zero (ne_of_gt hv.1) (Real.sqrt_pos.mpr hv.2).ne')
  let φd : Fin 2 → (Par × ℝ) → ℝ → ℝ := ![fun p x => deriv (D.zeta p.1 p.2) x,
    fun p x => pcV0bar (pcP0 F uc p.1) (D.zeta p.1 p.2) (D.mu0 p.1 p.2) x]
  have hφd : ∀ i : Fin 2, JetFam KP1 I 3 (φd i) := fun i => by fin_cases i; exacts [hζ_1, hV0_J3]
  have hden_J3 : JetFam KP1 I 3 (fun p x => -2 / (deriv (D.zeta p.1 p.2) x *
      Real.sqrt (pcV0bar (pcP0 F uc p.1) (D.zeta p.1 p.2) (D.mu0 p.1 p.2) x))) :=
    (JetFam.comp hI_u 3 hW hΘ_den hφd (fun p hp x hx => by
      have hx2 : x ∈ I2 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      exact ⟨lt_of_lt_of_le D.hdm (hζ_d1 p.1 hp.1 p.2 hp.2 x hx2).1, hV0_pos p.1 hp.1 p.2 hp.2 x hx2⟩)).congr
      fun _ _ _ _ => rfl
  exact (hA2_J3.mul hI_u 3 hden_J3).congr fun _ _ _ _ => by unfold pcForcing2X; ring

/-! ### Section 4: Goal 2 headline theorem `exists_pc_mu2_B1hat` -/

/-- **Goal 2 (`lem:cha-PCcoord` (2), `eq:cha-defect-odd`, `eq:cha-weberOlver`, `eq:cha-mu2r` at `m = 1`)**:
from `SoftPCCoordC6Data` + `HypOn F K` + `EK F K 1 r`, constructs the shrunk energy half-width `δ₁ ∈ (0, δ₀]`,
the `z`-radius `Rz = dm * η / 2`, the first-order shift `μ₂(μ, α)` (`muS 1`), and the bounded `C^1` corrector
`B̂₁(μ, α, z)` on `[-Rz, Rz]` with uniform bounds, joint continuity, and the exact cancellation identity:
for all `x ∈ [-η, η]` with `|ζ(μ, α, x)| ≤ Rz`,
`pcDefectA2Zero - μ₂ ζ' √V̄₀ = -(1/2) ζ' √V̄₀ ((ζ² - 4 μ₀) ∂_z B̂₁(ζ) + ζ B̂₁(ζ))`. -/
theorem exists_pc_mu2_B1hat {Par : Type*} [TopologicalSpace Par] (F : SymbolFamily Par)
    {K : Set Par} (hK : IsCompact K) (hH : HypOn F K) {r : ℕ} (hEK : EK F K 1 r)
    {η : ℝ} (hη : 0 < η) (uc : Par → ℝ)
    (huc_spec : ∀ μ ∈ K, 0 < uc μ ∧ uc μ < F.L ∧ fPlus F.L (F.G 0 μ) (F.B 0 μ) (uc μ) = F.bandHi μ)
    (D : SoftPCCoordC6Data F K η uc) :
    ∃ (δ1 Rz Cmu1 Cmu2 CB1 : ℝ) (mu2 : Par → ℝ → ℝ) (B1hat : Par → ℝ → ℝ → ℝ),
      0 < δ1 ∧ δ1 ≤ D.δ0 ∧ Rz = D.dm * η / 2 ∧ 0 < Rz ∧ 0 ≤ Cmu1 ∧ Cmu1 * D.dp ^ 2 ≤ 1 ∧ 16 * Cmu1 ≤ Rz ^ 2 ∧
      0 ≤ Cmu2 ∧ 0 ≤ CB1 ∧
      (∀ μ ∈ K, ∀ α, |α| ≤ δ1 → |D.mu0 μ α| ≤ Cmu1) ∧
      (∀ μ ∈ K, ∀ α, |α| ≤ δ1 → |mu2 μ α| ≤ Cmu2) ∧
      (∀ μ ∈ K, ∀ α ∈ Icc (-δ1) δ1, ∀ i ≤ 1, ∀ z ∈ Icc (-Rz) Rz,
        |iteratedDerivWithin i (B1hat μ α) (Icc (-Rz) Rz) z| ≤ CB1) ∧
      ContinuousOn (fun p : Par × ℝ => mu2 p.1 p.2) (K ×ˢ Icc (-δ1) δ1) ∧
      ContinuousOn (fun p : Par × ℝ × ℝ => B1hat p.1 p.2.1 p.2.2) (K ×ˢ Icc (-δ1) δ1 ×ˢ Icc (-Rz) Rz) ∧
      (∀ μ ∈ K, ∀ α ∈ Icc (-δ1) δ1, ∀ x ∈ Icc (-η) η, |D.zeta μ α x| ≤ Rz →
        pcDefectA2ZeroAt (pcP0 F uc μ) (pcP2 F uc μ) (pcQ2 F uc μ) (D.zeta μ α) (D.mu0 μ α) x -
          mu2 μ α * (deriv (D.zeta μ α) x * Real.sqrt (pcV0bar (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) x)) =
          -(1 / 2) * (deriv (D.zeta μ α) x * Real.sqrt (pcV0bar (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) x)) *
            ((D.zeta μ α x ^ 2 - 4 * D.mu0 μ α) *
              derivWithin (B1hat μ α) (Icc (-Rz) Rz) (D.zeta μ α x) +
              D.zeta μ α x * B1hat μ α (D.zeta μ α x))) := by
  have hR6 : PrincipalReg F K 6 := principalReg_mono (EK.one_reg hEK).1 (by norm_num)
  have hR2 : PrincipalReg F K 2 := principalReg_mono hR6 (by norm_num)
  have huc_cont : ContinuousOn uc K := continuousOn_uc_of_hyp F hH hR2 uc huc_spec
  have hdp : 0 < D.dp := lt_of_lt_of_le D.hdm D.hdmp
  have hCmu0 : 0 < D.Cmu0 := lt_of_lt_of_le D.hcmu0 D.hCmu0
  set Rz : ℝ := D.dm * η / 2
  have hRz : 0 < Rz := by have := D.hdm; positivity
  set δ1 : ℝ := min (min D.δ0 (Rz / (2 * D.cZ))) (min (Rz ^ 2 / (16 * D.Cmu0)) (1 / (D.Cmu0 * D.dp ^ 2)))
  have hδ1 : 0 < δ1 := by
    have := D.hδ0; have := D.hcZ; positivity
  have hδ1_le : δ1 ≤ D.δ0 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ1_cZ : D.cZ * δ1 ≤ Rz / 2 := by
    have h1 : δ1 ≤ Rz / (2 * D.cZ) := (min_le_left _ _).trans (min_le_right _ _)
    have := D.hcZ
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  set Cmu1 : ℝ := D.Cmu0 * δ1
  have hCmu1_nn : 0 ≤ Cmu1 := by positivity
  have h16 : 16 * Cmu1 ≤ Rz ^ 2 := by
    have h1 : δ1 ≤ Rz ^ 2 / (16 * D.Cmu0) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h1; dsimp only [Cmu1]; linarith
  have hCmu1_dp : Cmu1 * D.dp ^ 2 ≤ 1 := by
    have h1 : δ1 ≤ 1 / (D.Cmu0 * D.dp ^ 2) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1; dsimp only [Cmu1]; linarith
  -- `|mu0 μ α| ≤ Cmu1` and `0 ≤ mu0 μ α` for `α ∈ [0, δ1]` via MVT on `mu0`
  have hmu0_mvt : ∀ μ ∈ K, ∀ α, |α| ≤ δ1 → |D.mu0 μ α| ≤ Cmu1 := by
    intro μ hμ α hα
    rcases eq_or_ne α 0 with rfl | hα0
    · rw [D.mu0_zero μ hμ, abs_zero]; exact hCmu1_nn
    have hcd := (D.mu0_deriv μ hμ).1
    have hdiff : ∀ t : ℝ, DifferentiableAt ℝ (D.mu0 μ) t := fun t => hcd.differentiable one_ne_zero t
    rcases lt_or_gt_of_ne hα0 with hneg | hpos
    · obtain ⟨ξ, hξ, hEq⟩ := exists_deriv_eq_slope (D.mu0 μ) hneg (hcd.continuous.continuousOn)
        (fun t _ => (hdiff t).differentiableWithinAt)
      rw [D.mu0_zero μ hμ, zero_sub, zero_sub, neg_div_neg_eq] at hEq
      have hξ_bd : |ξ| ≤ D.δ0 := abs_le.mpr ⟨by linarith [(abs_le.mp hα).1, hξ.1], by linarith [hξ.2, D.hδ0]⟩
      have hd := D.mu0_slope μ hμ ξ hξ_bd
      have heq' : D.mu0 μ α = deriv (D.mu0 μ) ξ * α := ((eq_div_iff hα0).mp hEq).symm
      rw [heq', abs_mul, abs_of_pos (lt_of_lt_of_le D.hcmu0 hd.1)]
      exact mul_le_mul hd.2 hα (abs_nonneg _) hCmu0.le
    · obtain ⟨ξ, hξ, hEq⟩ := exists_deriv_eq_slope (D.mu0 μ) hpos (hcd.continuous.continuousOn)
        (fun t _ => (hdiff t).differentiableWithinAt)
      rw [D.mu0_zero μ hμ, sub_zero, sub_zero] at hEq
      have hξ_bd : |ξ| ≤ D.δ0 := abs_le.mpr ⟨by linarith [hξ.1, D.hδ0], by linarith [(abs_le.mp hα).2, hξ.2]⟩
      have hd := D.mu0_slope μ hμ ξ hξ_bd
      have heq' : D.mu0 μ α = deriv (D.mu0 μ) ξ * α := ((eq_div_iff hα0).mp hEq).symm
      rw [heq', abs_mul, abs_of_pos (lt_of_lt_of_le D.hcmu0 hd.1)]
      exact mul_le_mul hd.2 hα (abs_nonneg _) hCmu0.le
  have hmu0_nn : ∀ μ ∈ K, ∀ α ∈ Icc 0 δ1, 0 ≤ D.mu0 μ α := by
    intro μ hμ α hα
    rcases eq_or_lt_of_le hα.1 with rfl | hpos
    · rw [D.mu0_zero μ hμ]
    have hcd := (D.mu0_deriv μ hμ).1
    obtain ⟨ξ, hξ, hEq⟩ := exists_deriv_eq_slope (D.mu0 μ) hpos (hcd.continuous.continuousOn)
      (fun t _ => (hcd.differentiable one_ne_zero t).differentiableWithinAt)
    rw [D.mu0_zero μ hμ, sub_zero, sub_zero] at hEq
    have hξ_bd : |ξ| ≤ D.δ0 := abs_le.mpr ⟨by linarith [hξ.1, D.hδ0], by linarith [hα.2, hξ.2, hδ1_le]⟩
    have hd := (D.mu0_slope μ hμ ξ hξ_bd).1
    have heq' : D.mu0 μ α = deriv (D.mu0 μ) ξ * α := ((eq_div_iff hpos.ne').mp hEq).symm
    rw [heq']; exact mul_nonneg (lt_of_lt_of_le D.hcmu0 hd).le hα.1
  -- Construct `ζInv` on `[-Rz, Rz]`
  set KP1 := K ×ˢ Icc (-δ1) δ1
  have hsubKP : KP1 ⊆ K ×ˢ Icc (-D.δ0) D.δ0 := prod_mono Subset.rfl (Icc_subset_Icc (by linarith) hδ1_le)
  have hζ_jet1 := D.zeta_jet.mono_set hsubKP
  have hζ_lo : ∀ μ ∈ K, ∀ α ∈ Icc (-δ1) δ1, D.zeta μ α (-η) < -Rz := by
    intro μ hμ α hα
    have hα_bd : |α| ≤ D.δ0 := (abs_le.mpr hα).trans hδ1_le
    have h0 := D.zeta_alpha μ hμ α hα_bd
    have hcd := (D.zeta_jet.1 (μ, α) ⟨hμ, abs_le.mp hα_bd⟩).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 6)
    have hdiff : ∀ x ∈ Ioo (-η) 0, DifferentiableAt ℝ (D.zeta μ α) x := fun x hx =>
      (hcd.contDiffAt (Icc_mem_nhds (by linarith [hx.1, D.hε]) (by linarith [hx.2, D.hε]))).differentiableAt (by simp)
    obtain ⟨ξ, hξ, hEq⟩ := exists_deriv_eq_slope (D.zeta μ α) (by linarith : -η < 0)
      (hcd.continuousOn.mono (Icc_subset_Icc (by linarith [D.hε]) (by linarith [D.hε])))
      (fun x hx => (hdiff x hx).differentiableWithinAt)
    have hd := (D.zeta_deriv μ hμ α hα_bd ξ (abs_le.mpr ⟨by linarith [hξ.1], by linarith [hξ.2]⟩)).1
    have hsub : D.zeta μ α 0 - D.zeta μ α (-η) = deriv (D.zeta μ α) ξ * η := by
      rw [sub_neg_eq_add, zero_add] at hEq; exact ((eq_div_iff hη.ne').mp hEq).symm
    have h0' : D.zeta μ α 0 ≤ Rz / 2 := by
      calc D.zeta μ α 0 ≤ |D.zeta μ α 0| := le_abs_self _
        _ ≤ D.cZ * |α| := h0
        _ ≤ D.cZ * δ1 := mul_le_mul_of_nonneg_left (abs_le.mpr hα) D.hcZ.le
        _ ≤ Rz / 2 := hδ1_cZ
    dsimp only [Rz] at *; nlinarith
  have hζ_hi : ∀ μ ∈ K, ∀ α ∈ Icc (-δ1) δ1, Rz < D.zeta μ α η := by
    intro μ hμ α hα
    have hα_bd : |α| ≤ D.δ0 := (abs_le.mpr hα).trans hδ1_le
    have h0 := D.zeta_alpha μ hμ α hα_bd
    have hcd := (D.zeta_jet.1 (μ, α) ⟨hμ, abs_le.mp hα_bd⟩).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 6)
    have hdiff : ∀ x ∈ Ioo 0 η, DifferentiableAt ℝ (D.zeta μ α) x := fun x hx =>
      (hcd.contDiffAt (Icc_mem_nhds (by linarith [hx.1, D.hε]) (by linarith [hx.2, D.hε]))).differentiableAt (by simp)
    obtain ⟨ξ, hξ, hEq⟩ := exists_deriv_eq_slope (D.zeta μ α) hη
      (hcd.continuousOn.mono (Icc_subset_Icc (by linarith [D.hε]) (by linarith [D.hε])))
      (fun x hx => (hdiff x hx).differentiableWithinAt)
    have hd := (D.zeta_deriv μ hμ α hα_bd ξ (abs_le.mpr ⟨by linarith [hξ.1], by linarith [hξ.2]⟩)).1
    have hsub : D.zeta μ α η - D.zeta μ α 0 = deriv (D.zeta μ α) ξ * η := by
      rw [sub_zero] at hEq; exact ((eq_div_iff hη.ne').mp hEq).symm
    have h0' : -(Rz / 2) ≤ D.zeta μ α 0 := by
      have : |D.zeta μ α 0| ≤ Rz / 2 := h0.trans ((mul_le_mul_of_nonneg_left (abs_le.mpr hα) D.hcZ.le).trans hδ1_cZ)
      exact (abs_le.mp this).1
    dsimp only [Rz] at *; nlinarith
  obtain ⟨ζInv, hζInv_spec, hζInv_left, hζInv_jet⟩ :=
    exists_zetaInv_jetFam3 hη D.hε D.hdm hRz hζ_jet1
      (fun μ hμ α hα x hx => D.zeta_deriv μ hμ α ((abs_le.mpr hα).trans hδ1_le) x (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩))
      hζ_lo hζ_hi
  -- Compose `pcForcing2X` with `ζInv` to get `f2` (`JetFam KP1 (Icc (-Rz) Rz) 3`)
  have hFX_jet := pcForcing2X_jetFam F hη hH hEK uc huc_cont D hδ1_le
    (fun μ hμ α hα => (le_abs_self _).trans (hmu0_mvt μ hμ α (abs_le.mpr hα))) hCmu1_dp
  set f2 : Par → ℝ → ℝ → ℝ := fun μ α z =>
    pcForcing2X (pcP0 F uc μ) (pcP2 F uc μ) (pcQ2 F uc μ) (D.zeta μ α) (D.mu0 μ α) (ζInv μ α z)
  have hf2_jet : JetFam KP1 (Icc (-Rz) Rz) 3 (fun p => f2 p.1 p.2) :=
    JetFam.comp_right (by linarith : -η < η) (by linarith : -Rz < Rz) 3 hFX_jet hζInv_jet
      (fun p hp z hz => (hζInv_spec p.1 hp.1 p.2 hp.2 z hz).1)
  -- Uniform `C^3` bound on `f2` over compact `KP1 × [-Rz, Rz]`
  have hKP1_comp : IsCompact KP1 := hK.prod isCompact_Icc
  have hf2_bd_ex : ∃ M : ℝ, 0 ≤ M ∧ ∀ μ ∈ K, ∀ α ∈ Icc (-δ1) δ1, ∀ j ≤ 3, ∀ z ∈ Icc (-Rz) Rz,
      |iteratedDerivWithin j (f2 μ α) (Icc (-Rz) Rz) z| ≤ M := by
    have hcont : ContinuousOn (fun w : (Par × ℝ) × ℝ =>
        ∑ j ∈ Finset.range 4, |iteratedDerivWithin j (f2 w.1.1 w.1.2) (Icc (-Rz) Rz) w.2|) (KP1 ×ˢ Icc (-Rz) Rz) :=
      continuousOn_finsetSum _ fun j hj => (hf2_jet.2 j (by have := Finset.mem_range.mp hj; omega)).abs
    obtain ⟨M, hM⟩ := (hKP1_comp.prod isCompact_Icc).exists_bound_of_continuousOn hcont
    refine ⟨max M 0, le_max_right _ _, fun μ hμ α hα j hj z hz => ?_⟩
    have h1 := hM ((μ, α), z) ⟨⟨hμ, hα⟩, hz⟩
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at h1
    have h2 := Finset.single_le_sum (f := fun i => |iteratedDerivWithin i (f2 μ α) (Icc (-Rz) Rz) z|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (by omega : j < 4))
    exact h2.trans (h1.trans (le_max_left _ _))
  obtain ⟨M, hM0, hf2_bd⟩ := hf2_bd_ex
  -- Invoke `exists_soft_pc_shift_corr` (`PCCoordSoft.lean`)
  have hf2_cont : ContinuousOn (fun p : Par × ℝ × ℝ => f2 p.1 p.2.1 p.2.2) (K ×ˢ Icc (-δ1) δ1 ×ˢ Icc (-Rz) Rz) := by
    have h0 := hf2_jet.cont
    have hmap : Continuous (fun p : Par × ℝ × ℝ => ((p.1, p.2.1), p.2.2)) := by fun_prop
    exact (h0.comp (hmap.continuousOn (s := K ×ˢ Icc (-δ1) δ1 ×ˢ Icc (-Rz) Rz))
      (fun p hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)).congr (fun _ _ => rfl)
  have hf2_0cont : ∀ j < 3, ContinuousOn (fun p : Par × ℝ => iteratedDerivWithin j (f2 p.1 p.2) (Icc (-Rz) Rz) 0) KP1 :=
    fun j hj => ((hf2_jet.2 j (by omega)).comp (continuousOn_id.prodMk continuousOn_const)
      (fun p hp => ⟨hp, by linarith, by linarith⟩)).congr (fun _ _ => rfl)
  obtain ⟨mu2, B1hat, Cmu2, CB1, hCmu2, hCB1, _, hODE, hmu2_bd, hB1_bd, hmu2_cont, hB1_cont, _, _⟩ :=
    exists_soft_pc_shift_corr hδ1 hCmu1_nn hRz hM0 h16 hmu0_mvt (D.mu0_cont.mono hsubKP)
      D.mu0_zero hmu0_nn (fun μ hμ α hα => hf2_jet.1 (μ, α) ⟨hμ, hα⟩) hf2_bd hf2_cont hf2_0cont
  -- Check the exact cancellation identity on `x ∈ [-η, η]` with `|ζ(x)| ≤ Rz`
  obtain ⟨_, _, hV0_pos⟩ := pcV0bar_pcG0_jetFam F hη D.hε D.hdm hH hR6 uc huc_cont D.uc_eps hζ_jet1
    (fun μ hμ α hα x hx => D.zeta_deriv μ hμ α ((abs_le.mpr hα).trans hδ1_le) x (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩))
    (D.mu0_cont.mono hsubKP) (fun μ hμ α hα => (le_abs_self _).trans (hmu0_mvt μ hμ α (abs_le.mpr hα))) hCmu1_dp
  refine ⟨δ1, Rz, Cmu1, Cmu2, CB1, mu2, B1hat,
    hδ1, hδ1_le, rfl, hRz, hCmu1_nn, hCmu1_dp, h16, hCmu2, hCB1,
    hmu0_mvt, hmu2_bd, hB1_bd, hmu2_cont, hB1_cont, ?_⟩
  intro μ hμ α hα x hx hzx
  have hz_in : D.zeta μ α x ∈ Icc (-Rz) Rz := abs_le.mp hzx
  have hode_x := hODE μ hμ α hα (D.zeta μ α x) hz_in
  have hinv_x : ζInv μ α (D.zeta μ α x) = x := hζInv_left μ hμ α hα x hx hz_in
  have hf2_x : f2 μ α (D.zeta μ α x) =
      pcForcing2X (pcP0 F uc μ) (pcP2 F uc μ) (pcQ2 F uc μ) (D.zeta μ α) (D.mu0 μ α) x := by
    dsimp only [f2]; rw [hinv_x]
  dsimp only at hode_x
  rw [hf2_x] at hode_x
  set d := deriv (D.zeta μ α) x * Real.sqrt (pcV0bar (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) x)
  have hd_pos : 0 < d := mul_pos
    (lt_of_lt_of_le D.hdm (D.zeta_deriv μ hμ α ((abs_le.mpr hα).trans hδ1_le) x (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)).1)
    (Real.sqrt_pos.mpr (hV0_pos μ hμ α hα x ⟨by linarith [hx.1], by linarith [hx.2]⟩))
  have hmul := congrArg (fun t => -(1 / 2 : ℝ) * d * t) hode_x
  dsimp only [pcForcing2X] at hmul
  have hsimp : -(1 / 2 : ℝ) * d * (-2 * pcDefectA2ZeroAt (pcP0 F uc μ) (pcP2 F uc μ) (pcQ2 F uc μ) (D.zeta μ α) (D.mu0 μ α) x / d +
      2 * mu2 μ α) =
      pcDefectA2ZeroAt (pcP0 F uc μ) (pcP2 F uc μ) (pcQ2 F uc μ) (D.zeta μ α) (D.mu0 μ α) x - mu2 μ α * d := by
    field_simp [hd_pos.ne']; ring
  rw [hsimp] at hmul
  exact hmul.symm

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.exists_pc_mu2_B1hat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_pc_mu2_B1hat

end FormalResearch.JacobiEigenvectors.Charts
