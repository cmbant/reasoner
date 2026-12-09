module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.BulkWeberChain
public import FormalResearch.JacobiEigenvectors.Charts.BulkWeberChainWeights

/-!
# Paper J, charts (P1): `BulkWeberCore.ofCoord`

Source: `charts.tex` `thm:cha-I`, `prop:cha-halfrow`, `lem:cha-weber-env`; `thmA.tex` `eq:tha-matchF`, `eq:tha-matchO`.

`BulkWeberCore.ofCoord` builds the core of the bulk Weber chart at order `m = 1` from
* the coordinate inputs (`WeberCoordInputs`: `turn_eq`, `Hz_lb`, `matchF`, `matchO`, `Y_bound`, the conclusions of `exists_bulk_weber_coord`),
* the cover inputs (`WeberCoverInputs`: the constants and `overlap_in_well`, `theta_margin` of `local_bulk_cover_of_geom`),
* the forbidden-collar integrand (`ForbiddenAction`, for `W_mono`),
* the lattice-exactness of the ladder symbols `pp`, `qq` (`weberPP`, `weberQQ` satisfy it),
* the leading corrector `g_0 >= c_g > 0`, and
* the five defect fields `WeberDefectInputs` (the corrector analysis, package P4),
with the chain `weberChain` and every other field proved (`weberChain_valid`).  `exists_bulkWeberCore` chooses the constants.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Finset FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.Engine

/-- **The coordinate inputs** (the conclusions of `exists_bulk_weber_coord`, `prop:cha-halfrow` (a), `eq:tha-matchF`, `eq:tha-matchO`). -/
structure WeberCoordInputs {Par : Type*} (F : SymbolFamily Par) (P : Set Par) (Jlo Jhi c σ cH : ℝ) (Y Hz : Par → ℝ → ℝ → ℝ) : Prop where
  turn_eq : ∀ μ ∈ P, ∀ X ∈ Set.Icc Jlo Jhi, ∀ u ∈ Set.Icc 0 (c + σ), 4 * u - Y μ X u ^ 2 = (u - F.uMinus μ X) * Hz μ X u
  Hz_lb : ∀ μ ∈ P, ∀ X ∈ Set.Icc Jlo Jhi, ∀ u ∈ Set.Icc 0 (c + σ), cH ≤ Hz μ X u
  matchF : ∀ μ ∈ P, ∀ X ∈ Set.Icc Jlo Jhi, ∀ u ∈ Set.Icc 0 (F.uMinus μ X),
    (∫ v in u..(Y μ X u ^ 2 / 4), arccoshR (|Y μ X u| / (2 * Real.sqrt v)))
      = ∫ v in u..(F.uMinus μ X),
          arccoshR (SignType.sign (X - F.B 0 μ 0) * (X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v)))
  matchO : ∀ μ ∈ P, ∀ X ∈ Set.Icc Jlo Jhi, ∀ u ∈ Set.Icc (F.uMinus μ X) c,
    (∫ t in (Y μ X u)..(2 * Real.sqrt u), Real.sqrt (u - t ^ 2 / 4)) = thetaL F.L (F.G 0 μ) (F.B 0 μ) X u
  Y_bound : ∃ CY : ℝ, ∀ μ ∈ P, ∀ X ∈ Set.Icc Jlo Jhi, ∀ u ∈ Set.Icc 0 (c + σ), |Y μ X u| ≤ CY

/-- **The cover inputs** (the constants and the block geometry of `local_bulk_cover_of_geom`, `lem:tha-geom`). -/
structure WeberCoverInputs {Par : Type*} (F : SymbolFamily Par) (P : Set Par) (Jlo Jhi c' c σ cH : ℝ) : Prop where
  geom_pos : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L ∧ 0 < cH ∧ Jlo ≤ Jhi
  overlap_in_well : ∀ μ ∈ P, ∀ X ∈ Set.Icc Jlo Jhi, F.uMinus μ X + σ ≤ c' ∧ c < F.uPlus μ X - σ
  theta_margin : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ μ ∈ P, ∀ X ∈ Set.Icc Jlo Jhi, ∀ u ∈ Set.Icc c' c,
    |X - F.B 0 μ u| ≤ (1 - ε) * (2 * Real.sqrt (E0 F.L (F.G 0 μ) u))

/-- The nodes `u_k`, `0 <= k <= N_R`, lie in `[0, c]`. -/
lemma uNode_mem_weberNR {c h : ℝ} (hh : 0 < h) {k : ℤ} (hk0 : 0 ≤ k) (hk : k ≤ weberNR c h) :
    0 ≤ uNode h k ∧ uNode h k ≤ c := by
  have h1 := uNode_weberNR_le (c := c) hh
  have h2 : (k : ℝ) ≤ ((weberNR c h : ℤ) : ℝ) := by exact_mod_cast hk
  have h3 : (0 : ℝ) ≤ k := by exact_mod_cast hk0
  unfold uNode at h1 ⊢
  constructor <;> nlinarith

lemma neg_half_eq {h : ℝ} (hh : 0 < h) (k : ℤ) : -(uNode h k / h) = -((k : ℝ) + 1 / 2) := by
  unfold uNode; rw [mul_div_cancel_right₀ _ hh.ne']

lemma step_L_eq {Par : Type*} (F : SymbolFamily Par) (N : ℕ) : F.L = ((N : ℝ) + 1) * F.step N := by
  unfold SymbolFamily.step FormalResearch.JB.stepSize
  field_simp

/-- **The core of the bulk Weber chart at `m = 1`** (module docstring): `chain mu X N = weberChain F c (Y mu X) (g0 mu X) (pp mu X N) (qq mu X N) mu X N`,
with the explicit constants `cs` (`C_E = 1`, `K_w` from `weber_env_row`, `c_m, K_D, K_A, K_B` from the defect inputs) and the threshold `N0`
(`5 h/2 <= c`, `h <= sigma`). -/
def BulkWeberCore.ofCoord {Par : Type*} [TopologicalSpace Par] {F : SymbolFamily Par} {P : Set Par} {Jlo Jhi c' c σ cH : ℝ}
    {Y Hz : Par → ℝ → ℝ → ℝ} (g0 : Par → ℝ → ℝ → ℝ) (pp qq : Par → ℝ → ℕ → ℝ → ℝ → ℝ)
    (hcoord : WeberCoordInputs F P Jlo Jhi c σ cH Y Hz) (hcover : WeberCoverInputs F P Jlo Jhi c' c σ cH)
    (hforb : ForbiddenAction F P Jlo Jhi) (cg : ℝ) (hcg : 0 < cg)
    (hg0 : ∀ μ ∈ P, ∀ X ∈ Set.Icc Jlo Jhi, ∀ u ∈ Set.Icc 0 c, cg ≤ g0 μ X u)
    (cs : ChainConsts) (hCE : cs.CE = 1) (hKw : WeberEnvRowBound cs.Kw c hcoord.Y_bound.choose F.L)
    (N0 : ℕ) (hN0 : ∀ N, N0 ≤ N → 5 / 2 * F.step N ≤ c ∧ F.step N ≤ σ)
    (hpp : ∀ μ ∈ P, ∀ X ∈ Set.Icc Jlo Jhi, ∀ N, N0 ≤ N → ∀ k ∈ Finset.Icc (-1 : ℤ) (weberNR c (F.step N)),
      pp μ X N (((k : ℝ) + 1) * F.step N) (F.step N) * Real.sqrt (((k : ℝ) + 1) * F.step N) = F.bondA μ N k)
    (hqq : ∀ μ ∈ P, ∀ X ∈ Set.Icc Jlo Jhi, ∀ N, N0 ≤ N → ∀ k ∈ Finset.Icc (0 : ℤ) (weberNR c (F.step N)),
      qq μ X N (((k : ℝ) + 1 / 2) * F.step N) (F.step N) = F.diagQ μ N X k)
    (hdef : WeberDefectInputs P Jlo Jhi F.step
      (fun μ X N => weberChain F c (Y μ X) (g0 μ X) (pp μ X N) (qq μ X N) μ X N) cs.cm cs.KD cs.KA cs.KB 1 N0) :
    BulkWeberCore F P Jlo Jhi 1 pcU pcV where
  cs := cs
  N0 := N0
  c' := c'
  c := c
  σ := σ
  cH := cH
  Y := Y
  Hz := Hz
  chain := fun μ X N => weberChain F c (Y μ X) (g0 μ X) (pp μ X N) (qq μ X N) μ X N
  geom_pos := hcover.geom_pos
  overlap_in_well := hcover.overlap_in_well
  turn_eq := hcoord.turn_eq
  Hz_lb := hcoord.Hz_lb
  matchF := hcoord.matchF
  matchO := hcoord.matchO
  Y_bound := hcoord.Y_bound
  shape := fun μ hμ X hX N hN => by
    obtain ⟨h52, _⟩ := hN0 N hN
    have hh : 0 < F.step N := FormalResearch.JB.stepSize_pos F.L_pos N
    exact ⟨rfl, rfl, by have := two_le_weberNR hh h52; simp only [weberChain]; omega,
      uNode_weberNR_le hh, lt_uNode_weberNR_succ hh⟩
  valid := fun μ hμ X hX N hN => by
    obtain ⟨h52, hσN⟩ := hN0 N hN
    have hh : 0 < F.step N := FormalResearch.JB.stepSize_pos F.L_pos N
    have hNR := two_le_weberNR hh h52
    have hCY := hcoord.Y_bound.choose_spec μ hμ X hX
    have hnode : ∀ k ∈ Icc (0 : ℤ) (weberNR c (F.step N)), 0 ≤ uNode (F.step N) k ∧ uNode (F.step N) k ≤ c :=
      fun k hk => uNode_mem_weberNR hh (mem_Icc.mp hk).1 (mem_Icc.mp hk).2
    have hσ := hcover.geom_pos.2.2.1
    refine weberChain_valid F c (Y μ X) (g0 μ X) (pp μ X N) (qq μ X N) μ X N cs hNR
      (hpp μ hμ X hX N hN) (hqq μ hμ X hX N hN) ?_ ?_ (hdef.cas_lb μ hμ X hX N hN) (hdef.defect0 μ hμ X hX N hN)
      (hdef.defect1 μ hμ X hX N hN) (hdef.A_bd μ hμ X hX N hN) (hdef.B_bd μ hμ X hX N hN)
    · -- `W_mono`: `C_E = 1` from `matchF` and the forbidden-collar integrand
      intro k hk j hj hkj
      rw [hCE, one_mul]
      obtain ⟨hk0, hkN⟩ := mem_Icc.mp hk
      obtain ⟨hj0, hjN⟩ := mem_Icc.mp hj
      have hnk := hnode k hk
      have hnj := hnode j hj
      have hf := hforb μ hμ X hX
      have key := ewell_mono_chain (h := F.step N) (um := F.uMinus μ X) (c := c) (σ := σ) (Yf := Y μ X) (Hz := Hz μ X)
        (f := fun v => arccoshR (SignType.sign (X - F.B 0 μ 0) * (X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v))))
        hh (hcoord.turn_eq μ hμ X hX)
        (fun u hu => lt_of_lt_of_le hcover.geom_pos.2.2.2.2.1 (hcoord.Hz_lb μ hμ X hX u hu))
        (hcoord.matchF μ hμ X hX) hf.1 hf.2
        (x := uNode (F.step N) k) (y := uNode (F.step N) j)
        (by unfold uNode; positivity)
        (by unfold uNode; have : (k : ℝ) ≤ j := by exact_mod_cast hkj
            nlinarith) (by linarith [hnj.2])
      simpa only [weberChain, neg_half_eq hh] using key
    · exact weberChain_envRows F c _ cs.Kw (Y μ X) (g0 μ X) (pp μ X N) (qq μ X N) μ X N hKw
        (fun k hk => hCY _ ⟨(hnode k hk).1, by linarith [(hnode k hk).2]⟩)
  A_bond := fun μ hμ X hX N hN k hk => rfl
  Q_diag := fun μ hμ X hX N hN k hk => rfl
  dd_sqrt := fun μ hμ X hX N hN s h' => ⟨rfl, rfl⟩
  omega_sqrt := fun μ hμ X hX N hN => rfl
  wf_eq := fun μ hμ X hX N hN k hk => by
    have hh : 0 < F.step N := FormalResearch.JB.stepSize_pos F.L_pos N
    have hu : uNode (F.step N) k = ((k : ℝ) + 1 / 2) * F.step N := rfl
    have e1 := wWeb_zero_apply (Y μ X) hh ((k : ℝ) + 1 / 2)
    have e2 := wWeb_one_apply (Y μ X) hh ((k : ℝ) + 1 / 2)
    have hdu : ∀ a z : ℝ, deriv (ut pcU a) z = kappaBal a * deriv (pcU a) z := fun a z => by
      change deriv (fun w => kappaBal a * pcU a w) z = _
      rw [deriv_const_mul_field']
    have hdv : ∀ a z : ℝ, deriv (vt pcV a) z = Real.sqrt (Real.pi / 2) * (kappaBal a)⁻¹ * deriv (pcV a) z := fun a z => by
      change deriv (fun w => Real.sqrt (Real.pi / 2) * (kappaBal a)⁻¹ * pcV a w) z = _
      rw [deriv_const_mul_field']
    refine ⟨?_, ?_⟩
    · change wWeb (Y μ X) 0 (uNode (F.step N) k) (F.step N) = _
      rw [hu, e1, hdu]
    · change wWeb (Y μ X) 1 (uNode (F.step N) k) (F.step N) = _
      rw [hu, e2, hdv]
  rho_one := fun μ hμ X hX N hN k hk => ⟨rfl, rfl⟩
  W_def := fun μ hμ X hX N hN k hk => rfl
  M_def := fun μ hμ X hX N hN k hk => rfl
  corr_lead := ⟨cg, 0, hcg, g0, fun μ hμ X hX N hN k hk => by
    obtain ⟨h52, _⟩ := hN0 N hN
    have hh : 0 < F.step N := FormalResearch.JB.stepSize_pos F.L_pos N
    have hk' := mem_Icc.mp hk
    have hn := uNode_mem_weberNR hh hk'.1 hk'.2
    refine ⟨hg0 μ hμ X hX _ hn, ?_, ?_⟩
    · simp [weberChain]
    · simp [weberChain]⟩
  theta_margin := hcover.theta_margin


/-- For `N` large, `h = L/(N+1) <= t`. -/
lemma exists_step_le {Par : Type*} (F : SymbolFamily Par) {t : ℝ} (ht : 0 < t) : ∃ N3 : ℕ, ∀ N, N3 ≤ N → F.step N ≤ t := by
  refine ⟨⌈F.L / t⌉₊, fun N hN => ?_⟩
  have h1 : F.L / t ≤ (N : ℝ) + 1 := by
    have := Nat.le_ceil (F.L / t)
    have h2 : (⌈F.L / t⌉₊ : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  unfold SymbolFamily.step FormalResearch.JB.stepSize
  rw [div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ ht] at h1
  linarith

/-- **The core of the bulk Weber chart at `m = 1`, from the coordinate, the cover and the defect inputs** (`thm:cha-I` hypotheses,
`prop:cha-halfrow`).  The chain is `weberChain` and `Y`, `Hz`, `c'`, `c`, `sigma` are those of the inputs.  Extra hypotheses, beyond the
conclusions of `exists_bulk_weber_coord` and `local_bulk_cover_of_geom`:
* `hforb` (`ForbiddenAction`): the forbidden-collar integrand of `eq:tha-matchF` is non-negative and integrable (for `W_mono`; discharged
  from the forbidden-sign geometry of `bulkAF_pos`);
* `hg0`: the leading corrector `g_0 >= c_g > 0` on `[0, c]` (`g_0 = sqrt(1/V_0)` in P4; used for `corr_lead`);
* `hpp`, `hqq`: the ladder symbols are lattice-exact (`weberPP`, `weberQQ` are: `weberPP_chain_lattice`);
* `hdef`: the five defect fields (`WeberDefectInputs`): the corrector analysis, package P4. -/
theorem exists_bulkWeberCore {Par : Type*} [TopologicalSpace Par] {F : SymbolFamily Par} {P : Set Par} {Jlo Jhi c' c σ cH : ℝ}
    {Y Hz : Par → ℝ → ℝ → ℝ} (g0 : Par → ℝ → ℝ → ℝ) (pp qq : Par → ℝ → ℕ → ℝ → ℝ → ℝ)
    (hcoord : WeberCoordInputs F P Jlo Jhi c σ cH Y Hz) (hcover : WeberCoverInputs F P Jlo Jhi c' c σ cH)
    (hforb : ForbiddenAction F P Jlo Jhi)
    (hg0 : ∃ cg : ℝ, 0 < cg ∧ ∀ μ ∈ P, ∀ X ∈ Set.Icc Jlo Jhi, ∀ u ∈ Set.Icc 0 c, cg ≤ g0 μ X u)
    (hpp : ∃ N2 : ℕ, ∀ μ ∈ P, ∀ X ∈ Set.Icc Jlo Jhi, ∀ N, N2 ≤ N → ∀ k ∈ Finset.Icc (-1 : ℤ) (weberNR c (F.step N)),
      pp μ X N (((k : ℝ) + 1) * F.step N) (F.step N) * Real.sqrt (((k : ℝ) + 1) * F.step N) = F.bondA μ N k)
    (hqq : ∃ N2 : ℕ, ∀ μ ∈ P, ∀ X ∈ Set.Icc Jlo Jhi, ∀ N, N2 ≤ N → ∀ k ∈ Finset.Icc (0 : ℤ) (weberNR c (F.step N)),
      qq μ X N (((k : ℝ) + 1 / 2) * F.step N) (F.step N) = F.diagQ μ N X k)
    (hdef : ∃ (cm KD KA KB : ℝ) (N1 : ℕ), 0 < cm ∧ 0 ≤ KD ∧ 0 ≤ KA ∧ 0 ≤ KB ∧
      WeberDefectInputs P Jlo Jhi F.step
        (fun μ X N => weberChain F c (Y μ X) (g0 μ X) (pp μ X N) (qq μ X N) μ X N) cm KD KA KB 1 N1) :
    ∃ C : BulkWeberCore F P Jlo Jhi 1 pcU pcV, C.Y = Y ∧ C.Hz = Hz ∧ C.c' = c' ∧ C.c = c ∧ C.σ = σ ∧
      ∀ μ X N, C.chain μ X N = weberChain F c (Y μ X) (g0 μ X) (pp μ X N) (qq μ X N) μ X N := by
  obtain ⟨cg, hcg, hg0'⟩ := hg0
  obtain ⟨N2, hpp'⟩ := hpp
  obtain ⟨N2', hqq'⟩ := hqq
  obtain ⟨cm, KD, KA, KB, N1, hcm, hKD, hKA, hKB, hdef'⟩ := hdef
  obtain ⟨Kw, hKwpos, hKw⟩ := weber_env_row c hcoord.Y_bound.choose F.L
  obtain ⟨hc'0, hc'c, hσ, -, -, -⟩ := hcover.geom_pos
  have hc0 : 0 < c := by linarith
  obtain ⟨N3, hN3⟩ := exists_step_le F (lt_min hσ (by linarith : 0 < 2 * c / 5))
  let cs : ChainConsts :=
    { Λ := 1, CE := 1, cm := cm, KD := KD, Kw := Kw, KA := KA, KB := KB, Λ_ge := le_rfl, cm_pos := hcm,
      KD_nonneg := hKD, Kw_nonneg := hKwpos.le, KA_nonneg := hKA, KB_nonneg := hKB }
  have hN0 : ∀ N, max (max N1 (max N2 N2')) N3 ≤ N → 5 / 2 * F.step N ≤ c ∧ F.step N ≤ σ := fun N hN => by
    have := hN3 N ((le_max_right _ _).trans hN)
    exact ⟨by linarith [min_le_right σ (2 * c / 5)], this.trans (min_le_left _ _)⟩
  refine ⟨BulkWeberCore.ofCoord g0 pp qq hcoord hcover hforb cg hcg hg0' cs rfl hKw (max (max N1 (max N2 N2')) N3) hN0
    (fun μ hμ X hX N hN => hpp' μ hμ X hX N (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ((le_max_left _ _).trans hN)))
    (fun μ hμ X hX N hN => hqq' μ hμ X hX N (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ((le_max_left _ _).trans hN)))
    (hdef'.mono (le_trans (le_max_left _ _) (le_max_left _ _))), rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩

/-- The canonical ladder symbols `weberPP`, `weberQQ` are lattice-exact once `h <= sigma` (and `c + sigma < L`). -/
lemma weberPP_chain_lattice {Par : Type*} (F : SymbolFamily Par) {c σ : ℝ} (hcs : c + σ < F.L) (μ : Par) {N : ℕ}
    (hσ : F.step N ≤ σ) :
    ∀ k ∈ Finset.Icc (-1 : ℤ) (weberNR c (F.step N)),
      weberPP F μ N (((k : ℝ) + 1) * F.step N) (F.step N) * Real.sqrt (((k : ℝ) + 1) * F.step N) = F.bondA μ N k := by
  intro k hk
  have hh : 0 < F.step N := FormalResearch.JB.stepSize_pos F.L_pos N
  have hNR := weberNR_lt hh (step_L_eq F N) hcs hσ
  obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
  exact weberPP_lattice F μ N hk1 (lt_of_le_of_lt hk2 hNR)

/-- **Canonical symbols**: the core of `exists_bulkWeberCore` with `pp = weberPP`, `qq = weberQQ`; the lattice hypotheses are discharged. -/
theorem exists_bulkWeberCore_canonical {Par : Type*} [TopologicalSpace Par] {F : SymbolFamily Par} {P : Set Par} {Jlo Jhi c' c σ cH : ℝ}
    {Y Hz : Par → ℝ → ℝ → ℝ} (g0 : Par → ℝ → ℝ → ℝ)
    (hcoord : WeberCoordInputs F P Jlo Jhi c σ cH Y Hz) (hcover : WeberCoverInputs F P Jlo Jhi c' c σ cH)
    (hforb : ForbiddenAction F P Jlo Jhi)
    (hg0 : ∃ cg : ℝ, 0 < cg ∧ ∀ μ ∈ P, ∀ X ∈ Set.Icc Jlo Jhi, ∀ u ∈ Set.Icc 0 c, cg ≤ g0 μ X u)
    (hdef : ∃ (cm KD KA KB : ℝ) (N1 : ℕ), 0 < cm ∧ 0 ≤ KD ∧ 0 ≤ KA ∧ 0 ≤ KB ∧
      WeberDefectInputs P Jlo Jhi F.step
        (fun μ X N => weberChain F c (Y μ X) (g0 μ X) (weberPP F μ N) (weberQQ F μ N X) μ X N) cm KD KA KB 1 N1) :
    ∃ C : BulkWeberCore F P Jlo Jhi 1 pcU pcV, C.Y = Y ∧ C.Hz = Hz ∧ C.c' = c' ∧ C.c = c ∧ C.σ = σ ∧
      ∀ μ X N, C.chain μ X N = weberChain F c (Y μ X) (g0 μ X) (weberPP F μ N) (weberQQ F μ N X) μ X N := by
  obtain ⟨-, -, hσ, hcs, -, -⟩ := hcover.geom_pos
  obtain ⟨N3, hN3⟩ := exists_step_le F hσ
  exact exists_bulkWeberCore (pp := fun μ _ N => weberPP F μ N) (qq := fun μ X N => weberQQ F μ N X) g0 hcoord hcover hforb hg0
    ⟨N3, fun μ _ X _ N hN => weberPP_chain_lattice F hcs μ (hN3 N hN)⟩
    ⟨0, fun μ _ X _ N _ k _ => weberQQ_lattice F μ N X k⟩ hdef

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.exists_bulkWeberCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_bulkWeberCore

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.exists_bulkWeberCore_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_bulkWeberCore_canonical

end FormalResearch.JacobiEigenvectors.Charts
