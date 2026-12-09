module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Assembly.CorEigen
public import FormalResearch.JacobiEigenvectors.Assembly.CoverGlue
public import FormalResearch.JacobiEigenvectors.Assembly.M2BandSlope

/-!
# Paper J, Milestone M2: finite-cover gluing of `ThmAi`, `CorEigenS1`, and `CorEigen`

Source: Paper J `main_results.tex` `thm:A` (i) and `cor:eigen` (a)–(d); `app_thmA.tex`
"Back to `J_h`" ("finitely many localising neighbourhoods covering `K`").

## Proved here (guard-verified)

* `thmAi_of_local_layer4`: `ThmAi G K M` from local `Layer4Inputs G K' M` on a compact
  neighbourhood `K' ∈ 𝓝[K] μ` of every `μ ∈ K` (via `IsCompact.elim_nhdsWithin_subcover'`,
  `thmAi_assembled`, and `thmAi_of_cover`).
* `corEigenS1_of_local_layer4`: `CorEigenS1 G K` from local `Layer4Inputs G K' 1` near every
  `μ ∈ K` (pointwise in `μ`: `SmoothExt`, `EigenRule`, `ActionFormula` restrict to `K' ⊆ K`).
* `corEigen_of_local_layer4`: full `CorEigen G K M` (all of (a)–(d), for every `M : ℕ`) from
  local `Layer4Inputs G K' 1` only — items (b), (c), (d) are already unconditional via
  `M2BandSlope.lean` (`bandSlope_unconditional`), so no `Layer4Inputs G K' 0` is needed!
* `thmAi_zero_concl_of_one`: the conclusion of `ThmAi G K 0` from `ThmAi G K 1` and `DM G K 1`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.TheoremA

open Finset Set Filter Topology FormalResearch.JacobiEigenvectors.Setting
  FormalResearch.JacobiEigenvectors.Charts

variable {Par : Type*} [TopologicalSpace Par]

/-! ### Restriction of `SmoothExt`, `EigenRule`, `ActionFormula` to a subset -/

omit [TopologicalSpace Par] in
lemma SmoothExt.mono_set {G : SymbolFamily Par} {K K' : Set Par} {M : ℕ} {S : ℕ → Par → ℝ → ℝ} {δ Cn : ℝ}
    (h : SmoothExt G K M S δ Cn) (hsub : K' ⊆ K) : SmoothExt G K' M S δ Cn :=
  fun μ hμ j hj => h μ (hsub hμ) j hj

omit [TopologicalSpace Par] in
lemma EigenRule.mono_set {G : SymbolFamily Par} {K K' : Set Par} {M : ℕ} {S : ℕ → Par → ℝ → ℝ} {hM C : ℝ}
    (h : EigenRule G K M S hM C) (hsub : K' ⊆ K) : EigenRule G K' M S hM C :=
  ⟨h.1, fun μ hμ => h.2 μ (hsub hμ)⟩

omit [TopologicalSpace Par] in
lemma ActionFormula.mono_set {G : SymbolFamily Par} {K K' : Set Par} {S : ℕ → Par → ℝ → ℝ}
    (h : ActionFormula G K S) (hsub : K' ⊆ K) : ActionFormula G K' S :=
  fun μ hμ => h μ (hsub hμ)

/-! ### Finite-cover gluing of `ThmAi` from local `Layer4Inputs` -/

/-- **`ThmAi G K M` from local `Layer4Inputs`**: if every `μ ∈ K` has a compact neighbourhood
`K' ∈ 𝓝[K] μ` (`K' ⊆ K`) carrying `Layer4Inputs G K' M`, then `ThmAi G K M` holds on all of `K`. -/
theorem thmAi_of_local_layer4 {G : SymbolFamily Par} {K : Set Par} {M : ℕ}
    (hloc : IsCompact K → HypOn G K → DM G K M →
      ∀ μ ∈ K, ∃ K' : Set Par, K' ∈ 𝓝[K] μ ∧ K' ⊆ K ∧ IsCompact K' ∧ Nonempty (Layer4Inputs G K' M)) :
    ThmAi G K M := by
  intro hK hH hD
  choose K' hn hsub hc hL using hloc hK hH hD
  obtain ⟨t, ht⟩ := hK.elim_nhdsWithin_subcover' (fun μ hμ => K' μ hμ) hn
  have hcov : K ⊆ ⋃ i : ↥t, K' i.1.1 i.1.2 := by
    intro μ hμ
    have := ht hμ
    simp only [mem_iUnion] at this ⊢
    obtain ⟨i, hi, h⟩ := this
    exact ⟨⟨i, hi⟩, h⟩
  have hpiece : ∀ i : ↥t, ThmAi G (K' i.1.1 i.1.2) M := fun i => by
    obtain ⟨L⟩ := hL i.1.1 i.1.2
    exact thmAi_assembled G (K' i.1.1 i.1.2) M L.Kidx L.t0 L.U L.V L.cPC L.CPC L.CI L.PI
      L.ht0 L.SIu L.SIl L.hw L.hlt L.hJhi L.hJlo L.hwb L.hKidx
  exact thmAi_of_cover hcov (fun i => hsub i.1.1 i.1.2) (fun i => hc i.1.1 i.1.2) hpiece hK hH hD

/-! ### Local gluing of `CorEigenS1` and full `CorEigen` -/

/-- **`CorEigenS1 G K` from local `Layer4Inputs` at `M = 1`**: since `CorEigenS1` is pointwise in
`μ ∈ K`, a single compact piece `K' ⊆ K` containing `μ` with `Layer4Inputs G K' 1` suffices. -/
theorem corEigenS1_of_local_layer4 {G : SymbolFamily Par} {K : Set Par}
    (hloc : IsCompact K → HypOn G K → DM G K 1 →
      ∀ μ ∈ K, ∃ K' : Set Par, μ ∈ K' ∧ K' ⊆ K ∧ IsCompact K' ∧ Nonempty (Layer4Inputs G K' 1)) :
    CorEigenS1 G K := by
  intro hK hH hD S δ Cn hM C hδ hS hR hA μ hμ X hX
  obtain ⟨K', hμK', hK'K, hK'c, ⟨L1⟩⟩ := hloc hK hH hD μ hμ
  have hHK' : HypOn G K' := hH.mono_set hK'K
  have hDK' : DM G K' 1 := hD.mono_set hK'K
  obtain ⟨ι, hι, a, b, t0', δw, W, ht0', hδw, hcov, hone, hzero⟩ := layer4_windows L1 hK'c hHK' hDK'
  have hb := band_truncSM G 1
  refine corEigenS1_of_trunc_windows W ht0' hδw hcov ?_ ?_ hK'c hHK' hDK' S δ Cn hM C hδ
    (hS.mono_set hK'K) (hR.mono_set hK'K) (hA.mono_set hK'K) μ hμK' X hX
  · intro i μ' hμ' X' hXi hXb
    exact hone i μ' hμ' X' hXi (by rw [(hb μ').1, (hb μ').2]; exact hXb)
  · intro i μ' hμ' X' hXi hXb
    have h := hzero le_rfl i μ' hμ' X' hXi (by rw [(hb μ').1, (hb μ').2]; exact hXb)
    refine h.mono fun t ht => ?_
    rw [ht, actionS0_frozen_trunc_one]

/-- **Full `CorEigen G K M` (a)–(d) from local `Layer4Inputs` at `M = 1` only**: items (b), (c), (d)
are unconditional via `M2BandSlope.lean`; item (a) is `corEigenS1_of_local_layer4`. -/
theorem corEigen_of_local_layer4 {G : SymbolFamily Par} {K : Set Par} (M : ℕ)
    (hloc : IsCompact K → HypOn G K → DM G K 1 →
      ∀ μ ∈ K, ∃ K' : Set Par, μ ∈ K' ∧ K' ⊆ K ∧ IsCompact K' ∧ Nonempty (Layer4Inputs G K' 1)) :
    CorEigen G K M :=
  ⟨corEigenS1_of_local_layer4 hloc, corEigenInverse_m2 G K M, corEigenGap1_m2 G K,
    corEigenGapM_m2 G K M, corEigenCount_m2 G K⟩

/-! ### `ThmAi` at `M = 0` from `ThmAi` at `M = 1` (under `DM G K 1`) -/

/-- The conclusion of `ThmAi G K 0` from `ThmAi G K 1` under `DM G K 1`. -/
theorem thmAi_zero_concl_of_one {G : SymbolFamily Par} {K : Set Par}
    (h1 : ThmAi G K 1) (hK : IsCompact K) (hH : HypOn G K) (hD1 : DM G K 1) :
    ∃ (δ Cn C hM : ℝ) (S : ℕ → Par → ℝ → ℝ), 0 < δ ∧ SmoothExt G K 0 S δ Cn ∧
      ActionFormula G K S ∧ EigenRule G K 0 S hM C := by
  obtain ⟨δ, Cn, C, hM, S, hδ, hSm, hAct, hRule⟩ := h1 hK hH hD1
  have hD0 : DM G K 0 := dm_zero_of_dm G K 1 hK hD1
  obtain ⟨Cz, hz0, hzp, hzero⟩ := stepZeroD0 G K hK hH hD0
  set h0 : ℝ := min (min hM 1) (min hz0 (δ / (|Cz| + 1)))
  have hh0_pos : 0 < h0 := lt_min (lt_min hRule.1 one_pos) (lt_min hzp (div_pos hδ (by positivity)))
  refine ⟨δ, Cn, |C| + |Cn|, h0, S, hδ, ?_, hAct, hh0_pos, ?_⟩
  · intro μ hμ j hj
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst hj0
    obtain ⟨hcd, hbd⟩ := hSm μ hμ 0 (by omega)
    exact ⟨hcd.of_le (by norm_num), fun i hi x hx => hbd i (by omega) x hx⟩
  · intro μ hμ N hN X Um hE k
    have hhpos : 0 < G.step N := FormalResearch.JB.stepSize_pos G.L_pos N
    have hhM : G.step N ≤ hM := hN.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hh1 : G.step N ≤ 1 := hN.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hhz : G.step N ≤ hz0 := hN.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hhδ : G.step N ≤ δ / (|Cz| + 1) := hN.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hrule1 := hRule.2 μ hμ N hhM X Um hE k
    rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, one_mul, pow_one] at hrule1
    rw [Finset.sum_range_one, pow_zero, one_mul, pow_one]
    obtain ⟨hlo, hhi⟩ := hzero μ hμ N hhz X Um hE k
    have hCzh : |Cz| * G.step N < δ := by
      rw [le_div_iff₀ (by positivity)] at hhδ
      nlinarith [abs_nonneg Cz]
    have hXk_mem : X k ∈ Icc (G.bandLo μ - δ) (G.bandHi μ + δ) := by
      have h1 := neg_abs_le Cz
      have h2 := le_abs_self Cz
      constructor <;> nlinarith
    have hS1_bd : |S 1 μ (X k)| ≤ Cn := by
      simpa only [iteratedDerivWithin_zero] using (hSm μ hμ 1 le_rfl).2 0 (Nat.zero_le _) (X k) hXk_mem
    have hS1_abs : |S 1 μ (X k)| ≤ |Cn| := hS1_bd.trans (le_abs_self _)
    have hC_le : C * G.step N ^ 2 ≤ |C| * G.step N := by
      have hp : G.step N ^ 2 ≤ G.step N := by nlinarith only [hhpos, hh1]
      calc C * G.step N ^ 2 ≤ |C| * G.step N ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
        _ ≤ |C| * G.step N := mul_le_mul_of_nonneg_left hp (abs_nonneg _)
    have hsplit : S 0 μ (X k) - Real.pi * G.step N * ((k : ℕ) + 1 / 2) =
        (S 0 μ (X k) + G.step N * S 1 μ (X k) - Real.pi * G.step N * ((k : ℕ) + 1 / 2)) -
          G.step N * S 1 μ (X k) := by ring
    rw [hsplit]
    calc |_| ≤ |S 0 μ (X k) + G.step N * S 1 μ (X k) - Real.pi * G.step N * ((k : ℕ) + 1 / 2)| +
            |G.step N * S 1 μ (X k)| := abs_sub _ _
      _ ≤ C * G.step N ^ 2 + G.step N * |S 1 μ (X k)| := by rw [abs_mul, abs_of_pos hhpos]; linarith
      _ ≤ |C| * G.step N + G.step N * |Cn| := add_le_add hC_le (mul_le_mul_of_nonneg_left hS1_abs hhpos.le)
      _ = (|C| + |Cn|) * G.step N := by ring

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.thmAi_of_local_layer4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremA.thmAi_of_local_layer4

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.corEigenS1_of_local_layer4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremA.corEigenS1_of_local_layer4

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.corEigen_of_local_layer4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremA.corEigen_of_local_layer4

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.thmAi_zero_concl_of_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremA.thmAi_zero_concl_of_one

end FormalResearch.JacobiEigenvectors.TheoremA

end
