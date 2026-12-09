module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.BulkWeberCorrectorJetsGen

/-!
# Paper J, Phase III P4: the extended model symbols of the bulk Weber chain and their uniform smoothness

Source: `thm:eng-corr`, `prop:cha-halfrow`, `lem:cha-L` (`eq:cha-G4`, `eq:cha-V0`).

For the extended coordinate `Y = bulkWeberYExt F μ X` (the `C^4` Hestenes reflection of the matched coordinate below
`u = 0`, gap G3) the model symbols of the corrector theorem at `K = 0` are

* `bulkP0Ext F μ = hestenes4 (P₀)`, `P₀(s) = √((L - s) G₀(s))`;
* `bulkV0 F μ X = V0fun (P₀ ·) (Π₋ Y)`, i.e. `V₀ = P₀ (a - Z b/2)`;
* `bulkG0 F μ X = √(1/V₀)` (`g₀ = √(c₀/V₀)` with `c₀ = 1`);
* `bulkQQ0 F μ X = P₀ · weberLanger0` (the Langer symbol `𝒬₀`, equal to `X - B₀` on `[0, c + σ/2]`).

`bulk_uniform_data` collects the *uniform* (in `(μ, X) ∈ K × [Jlo, Jhi]`) smoothness bounds needed to apply the
uniform expansion `weber_symbolExp_family` of P3 to these symbols on a thickening `[-2η, c + 2η]` of the block, and the
uniform positivity `V₀ ≥ vlo/2` there (the mean value theorem from `V₀ ≥ vlo` on `[0, c + σ/2]` and a uniform bound on
`V₀'`).  All bounds come from compactness and the joint continuity of the jets (`JetFam`).
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology
open FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.TheoremA
open FormalResearch.JacobiEigenvectors.Engine

section Defs

variable {Par : Type*}

/-- The model symbol `P₀(s) = √((L - s) G₀(s))` of the chain symbols `P_h`. -/
def bulkP0 (F : SymbolFamily Par) (μ : Par) (s : ℝ) : ℝ := Real.sqrt ((F.L - s) * F.G 0 μ s)

/-- The `C^4` Hestenes extension of `P₀` below `s = 0` (the chain evaluates it only for `s ≥ 0`). -/
def bulkP0Ext (F : SymbolFamily Par) (μ : Par) : ℝ → ℝ := hestenes4 (bulkP0 F μ)

/-- `V₀ = P₀ Π₋(u,0)₁₂` of the extended coordinate. -/
def bulkV0 (F : SymbolFamily Par) (μ : Par) (X : ℝ) (u : ℝ) : ℝ :=
  V0fun (fun s _ => bulkP0Ext F μ s) (weberPiM (bulkWeberYExt F μ X)) u

/-- The leading corrector `g₀ = √(c₀/V₀)` with `c₀ = 1`. -/
def bulkG0 (F : SymbolFamily Par) (μ : Par) (X : ℝ) (u : ℝ) : ℝ := Real.sqrt (1 / bulkV0 F μ X u)

/-- The Langer symbol `𝒬₀ = P₀ (Π₊₁₁ + Π₋₁₁)(·, 0) = P₀ · weberLanger0`. -/
def bulkQQ0 (F : SymbolFamily Par) (μ : Par) (X : ℝ) (u : ℝ) : ℝ :=
  bulkP0Ext F μ u * weberLanger0 (bulkWeberYExt F μ X u) (deriv (bulkWeberYExt F μ X) u) u

lemma bulkV0_eq (F : SymbolFamily Par) (μ : Par) (X u : ℝ) :
    bulkV0 F μ X u = bulkP0Ext F μ u *
      weberV0sym (bulkWeberYExt F μ X u) (deriv (bulkWeberYExt F μ X) u) u := V0fun_weber _ _ u

lemma bulkP0Ext_eq (F : SymbolFamily Par) (μ : Par) {s : ℝ} (hs : 0 ≤ s) :
    bulkP0Ext F μ s = Real.sqrt ((F.L - s) * F.G 0 μ s) := by
  rw [bulkP0Ext, hestenes4_of_nonneg _ hs, bulkP0]

lemma bulkWeberYExt_eq (F : SymbolFamily Par) (μ : Par) (X : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    bulkWeberYExt F μ X s = bulkWeberY F μ X s := hestenes4_of_nonneg _ hs

end Defs

/-! ### Smoothness of the symbols of `Θ`-type -/

section Theta

lemma contDiff_weberV0sym {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x : Fin 3 → ℝ => weberV0sym (x 0) (x 1) (x 2)) := by
  have c0 : ContDiff ℝ n (fun x : Fin 3 → ℝ => x 0) := by fun_prop
  have c1 : ContDiff ℝ n (fun x : Fin 3 → ℝ => x 1) := by fun_prop
  have h1 : ContDiff ℝ n (fun x : Fin 3 → ℝ => (x 0 ^ 2 / 4 - x 2) * x 1 ^ 2) := by fun_prop
  have hA : ContDiff ℝ n (fun x : Fin 3 → ℝ => weberA0 (x 0) (x 1) (x 2)) := by
    unfold weberA0 weberFlowA weberQ0
    exact weberF1_contDiff.comp h1
  have hB : ContDiff ℝ n (fun x : Fin 3 → ℝ => weberB0 (x 0) (x 1) (x 2)) := by
    unfold weberB0 weberFlowB weberQ0
    exact c1.mul (weberF2_contDiff.comp h1)
  unfold weberV0sym
  exact hA.sub (c0.mul hB |>.div_const 2)

lemma contDiff_weberLanger0 {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x : Fin 3 → ℝ => weberLanger0 (x 0) (x 1) (x 2)) := by
  have c0 : ContDiff ℝ n (fun x : Fin 3 → ℝ => x 0) := by fun_prop
  have c1 : ContDiff ℝ n (fun x : Fin 3 → ℝ => x 1) := by fun_prop
  have h1 : ContDiff ℝ n (fun x : Fin 3 → ℝ => (x 0 ^ 2 / 4 - x 2) * x 1 ^ 2) := by fun_prop
  have hA : ContDiff ℝ n (fun x : Fin 3 → ℝ => weberA0 (x 0) (x 1) (x 2)) := by
    unfold weberA0 weberFlowA weberQ0
    exact weberF1_contDiff.comp h1
  have hB : ContDiff ℝ n (fun x : Fin 3 → ℝ => weberB0 (x 0) (x 1) (x 2)) := by
    unfold weberB0 weberFlowB weberQ0
    exact c1.mul (weberF2_contDiff.comp h1)
  have hq : ContDiff ℝ n (fun x : Fin 3 → ℝ => weberQ0 (x 0) (x 2)) := by
    unfold weberQ0; fun_prop
  unfold weberLanger0
  exact (c0.mul hA).sub ((contDiff_const.mul hq).mul hB)

end Theta

section JetCalculus

variable {Q : Type*} [TopologicalSpace Q] {S : Set Q}

/-- `Θ(Y, Y', u)` of a jet family `Y` of order `k + 1`, as a jet family of order `k` (the derivative is `derivWithin E`). -/
theorem jetFam_comp_Y {E : Set ℝ} (hE : UniqueDiffOn ℝ E) {k : ℕ} {Y : Q → ℝ → ℝ}
    (hY : JetFam S E (k + 1) Y) {Θ : (Fin 3 → ℝ) → ℝ} (hΘ : ContDiff ℝ (k : WithTop ℕ∞) Θ) :
    JetFam S E k (fun p u => Θ ![Y p u, derivWithin (Y p) E u, u]) := by
  have hφ : ∀ i, JetFam S E k
      (![fun p u => Y p u, fun p u => derivWithin (Y p) E u, fun _ u => u] i) := by
    intro i; fin_cases i
    · exact hY.mono_order (Nat.le_succ k)
    · exact hY.deriv hE
    · exact JetFam.id hE k
  have := JetFam.comp hE k (W := univ) isOpen_univ hΘ.contDiffOn hφ (fun _ _ _ _ => mem_univ _)
  refine this.congr fun p _ u _ => ?_
  beta_reduce
  congr 1
  funext i; fin_cases i <;> rfl

end JetCalculus

section Jets

variable {Par : Type*} [TopologicalSpace Par]

/-- The coordinate `Y` is a jet family of order `4` (gap G2). -/
theorem bulkWeberY_jetFam {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi c' c σ : ℝ}
    (hK : IsCompact K) (hhyp : HypOn F K) (hreg : PrincipalReg F K 5)
    (hband : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.bandLo μ < X ∧ X < F.bandHi μ)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L)
    (hoverlap : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X + σ ≤ c' ∧ c + σ < F.uPlus μ X) :
    JetFam (K ×ˢ Icc Jlo Jhi) (Icc 0 (c + σ)) 4 (fun p u => bulkWeberY F p.1 p.2 u) := by
  obtain ⟨cH, CY, M_Y, M_ext, -, -, -, -, -, -, -, -, -, hcd, hjc, -, -⟩ :=
    exists_bulk_weber_coord_C4 hK hhyp hreg hband hgeom hoverlap
  exact ⟨fun p hp => hcd p.1 hp.1 p.2 hp.2, hjc⟩

/-- `P₀` is a jet family of the order of `PrincipalReg`, on `[0, T]`, `T < L`. -/
theorem bulkP0_jetFam {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi T : ℝ} {r : ℕ}
    (hhyp : HypOn F K) (hreg : PrincipalReg F K r) (hT0 : 0 < T) (hTL : T < F.L) :
    JetFam (K ×ˢ Icc Jlo Jhi) (Icc 0 T) r (fun p u => bulkP0 F p.1 u) := by
  have hJ : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT0
  have hJL : UniqueDiffOn ℝ (Icc 0 F.L) := uniqueDiffOn_Icc F.L_pos
  have hsub : Icc 0 T ⊆ Icc 0 F.L := Icc_subset_Icc le_rfl hTL.le
  have hG : JetFam (K ×ˢ Icc Jlo Jhi) (Icc 0 T) r (fun p u => F.G 0 p.1 u) :=
    (JetFam.restrict (hreg.1 : JetFam K (Icc 0 F.L) r (F.G 0)) hJL hJ hsub).of_fst _
  let Θ : (Fin 2 → ℝ) → ℝ := fun z => Real.sqrt (z 0 * z 1)
  let W : Set (Fin 2 → ℝ) := {z | 0 < z 0 * z 1}
  have hW : IsOpen W := isOpen_lt continuous_const (by fun_prop)
  have hΘ : ContDiffOn ℝ r Θ W := ContDiffOn.sqrt (by fun_prop) (fun z hz => hz.ne')
  let φ : Fin 2 → (Par × ℝ) → ℝ → ℝ := ![fun _ u => F.L - u, fun p u => F.G 0 p.1 u]
  have hφ : ∀ i, JetFam (K ×ˢ Icc Jlo Jhi) (Icc 0 T) r (φ i) := by
    intro i; fin_cases i
    · exact (JetFam.const hJ (c := fun _ : Par × ℝ => F.L) continuousOn_const r).sub hJ (JetFam.id hJ r)
    · exact hG
  have hmem : ∀ p ∈ K ×ˢ Icc Jlo Jhi, ∀ u ∈ Icc 0 T, (fun i => φ i p u) ∈ W := by
    intro p hp u hu
    show 0 < (F.L - u) * F.G 0 p.1 u
    exact mul_pos (by linarith [hu.2]) (bulk_G_pos hhyp hp.1 (hsub hu))
  exact (JetFam.comp hJ r hW hΘ hφ hmem).congr fun p _ u _ => rfl

/-- **Uniform smoothness and positivity of the extended model symbols** (module docstring).  There are `η > 0`,
`0 < vlo`, `vhi`, `B ≥ 0` such that on `J = [-2η, c + 2η]` and uniformly in `(μ, X) ∈ K × [Jlo, Jhi]`:
`vlo/2 ≤ V₀ ≤ vhi`, `Y` has four and `P₀`, `g₀` three `B`-bounded derivatives (`BSB`), and `|𝒬₀| ≤ B`. -/
theorem bulk_uniform_data {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi c' c σ : ℝ}
    (hK : IsCompact K) (hhyp : HypOn F K) (hreg : PrincipalReg F K 5)
    (hband : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.bandLo μ < X ∧ X < F.bandHi μ)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L)
    (hoverlap : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X + σ ≤ c' ∧ c + σ < F.uPlus μ X) :
    ∃ η vlo vhi B : ℝ, 0 < η ∧ 4 * η ≤ σ ∧ 32 * η < c + σ ∧ 0 < vlo ∧ 0 ≤ B ∧
      (∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, ∀ u ∈ Icc (-(2 * η)) (c + 2 * η),
          vlo / 2 ≤ bulkV0 F μ X u ∧ bulkV0 F μ X u ≤ vhi) ∧
      (∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, BSB (Icc (-(2 * η)) (c + 2 * η)) 4 B (bulkWeberYExt F μ X)) ∧
      (∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, BSB (Icc (-(2 * η)) (c + 2 * η)) 3 B (bulkP0Ext F μ)) ∧
      (∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, BSB (Icc (-(2 * η)) (c + 2 * η)) 3 B (bulkG0 F μ X)) ∧
      (∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, ∀ u ∈ Icc (-(2 * η)) (c + 2 * η), |bulkQQ0 F μ X u| ≤ B) := by
  have hc0 : 0 < c := by linarith [hgeom.1, hgeom.2.1]
  have hσ : 0 < σ := hgeom.2.2.1
  have hctop : 0 < c + σ := by linarith
  set T : ℝ := c + σ with hT
  set S : Set (Par × ℝ) := K ×ˢ Icc Jlo Jhi with hS
  have hSc : IsCompact S := hK.prod isCompact_Icc
  set E : Set ℝ := Icc (-(T / 16)) T with hEdef
  have hE : UniqueDiffOn ℝ E := uniqueDiffOn_Icc (by linarith)
  -- jets of the extended coordinate and of `P₀`
  have hJY : JetFam S (Icc 0 T) 4 (fun p u => bulkWeberY F p.1 p.2 u) :=
    bulkWeberY_jetFam hK hhyp hreg hband hgeom hoverlap
  have hJYx : JetFam S E 4 (fun p u => bulkWeberYExt F p.1 p.2 u) := jetFam_hestenes4 hctop hJY
  have hJP : JetFam S (Icc 0 T) 4 (fun p u => bulkP0 F p.1 u) :=
    (bulkP0_jetFam (Jlo := Jlo) (Jhi := Jhi) hhyp hreg hctop hgeom.2.2.2).mono_order (by norm_num)
  have hJPx : JetFam S E 4 (fun p u => bulkP0Ext F p.1 u) := jetFam_hestenes4 hctop hJP
  -- pointwise smoothness at the interior points
  have hYcd : ∀ p ∈ S, ∀ x, -(T / 16) < x → x < T →
      ContDiffAt ℝ ((4 : ℕ) : WithTop ℕ∞) (bulkWeberYExt F p.1 p.2) x := fun p hp x h1 h2 =>
    (hJYx.1 p hp).contDiffAt (Icc_mem_nhds h1 h2)
  have hPcd : ∀ p ∈ S, ∀ x, -(T / 16) < x → x < T →
      ContDiffAt ℝ ((4 : ℕ) : WithTop ℕ∞) (bulkP0Ext F p.1) x := fun p hp x h1 h2 =>
    (hJPx.1 p hp).contDiffAt (Icc_mem_nhds h1 h2)
  have hderiv_eq : ∀ p ∈ S, ∀ x, -(T / 16) < x → x < T →
      derivWithin (bulkWeberYExt F p.1 p.2) E x = deriv (bulkWeberYExt F p.1 p.2) x :=
    fun p hp x h1 h2 => derivWithin_of_mem_nhds (Icc_mem_nhds h1 h2)
  -- the jets of `V₀` and of `𝒬₀` on `E`
  have hJV0E : JetFam S E 3 (fun p u => bulkP0Ext F p.1 u *
      weberV0sym (bulkWeberYExt F p.1 p.2 u) (derivWithin (bulkWeberYExt F p.1 p.2) E u) u) :=
    JetFam.mul hE 3 (hJPx.mono_order (by norm_num))
      (jetFam_comp_Y hE (k := 3) hJYx (Θ := fun x : Fin 3 → ℝ => weberV0sym (x 0) (x 1) (x 2))
        contDiff_weberV0sym)
  have hJQE : JetFam S E 0 (fun p u => bulkP0Ext F p.1 u *
      weberLanger0 (bulkWeberYExt F p.1 p.2 u) (derivWithin (bulkWeberYExt F p.1 p.2) E u) u) :=
    JetFam.mul hE 0 (hJPx.mono_order (by norm_num))
      (jetFam_comp_Y hE (k := 0) (hJYx.mono_order (by norm_num))
        (Θ := fun x : Fin 3 → ℝ => weberLanger0 (x 0) (x 1) (x 2)) contDiff_weberLanger0)
  -- the first thickening
  set η1 : ℝ := min (σ / 4) (T / 64) with hη1
  have hη1pos : 0 < η1 := lt_min (by linarith) (by linarith)
  have hη1a : η1 ≤ σ / 4 := min_le_left _ _
  have hη1b : η1 ≤ T / 64 := min_le_right _ _
  -- `BSB` bounds on `[-2η', c + 2η']` for `Y`, `P₀`, `V₀`, `𝒬₀`
  have hsubJ : ∀ η : ℝ, 0 < η → η ≤ η1 → Icc (-(2 * η)) (c + 2 * η) ⊆ E ∧
      (-(T / 16) < -(2 * η)) ∧ c + 2 * η < T := by
    intro η hη hη1'
    refine ⟨fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩, by linarith, by linarith⟩
  have hlr : ∀ η : ℝ, 0 < η → -(2 * η) < c + 2 * η := fun η hη => by linarith
  have hBY : ∀ η : ℝ, 0 < η → η ≤ η1 → ∃ B : ℝ, 0 ≤ B ∧
      ∀ p ∈ S, BSB (Icc (-(2 * η)) (c + 2 * η)) 4 B (bulkWeberYExt F p.1 p.2) := by
    intro η hη hη1'
    obtain ⟨hsub, h1, h2⟩ := hsubJ η hη hη1'
    exact bsb_of_jetFam hSc (hlr η hη) (hJYx.restrict hE (uniqueDiffOn_Icc (hlr η hη)) hsub)
      (fun p hp x hx => hYcd p hp x (by linarith [hx.1]) (by linarith [hx.2]))
  have hBP : ∀ η : ℝ, 0 < η → η ≤ η1 → ∃ B : ℝ, 0 ≤ B ∧
      ∀ p ∈ S, BSB (Icc (-(2 * η)) (c + 2 * η)) 3 B (bulkP0Ext F p.1) := by
    intro η hη hη1'
    obtain ⟨hsub, h1, h2⟩ := hsubJ η hη hη1'
    exact bsb_of_jetFam hSc (hlr η hη)
      ((hJPx.mono_order (by norm_num : 3 ≤ 4)).restrict hE (uniqueDiffOn_Icc (hlr η hη)) hsub)
      (fun p hp x hx => (hPcd p hp x (by linarith [hx.1]) (by linarith [hx.2])).of_le (by exact_mod_cast (by norm_num : 3 ≤ 4)))
  -- the bulk `V₀` bounds
  obtain ⟨vlo, vhi, hvlo, -, hVb⟩ := bulkWeber_V0 hK hhyp (principalReg_mono hreg (by norm_num : 4 ≤ 5))
    hband hgeom hoverlap
  have hη1sub : ∀ η : ℝ, 0 < η → η ≤ η1 → Icc (-(2 * η)) (c + 2 * η) ⊆ Icc (-(2 * η1)) (c + 2 * η1) :=
    fun η hη hηη1 x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hlr1 := hlr η1 hη1pos
  obtain ⟨hsub1, -, -⟩ := hsubJ η1 hη1pos le_rfl
  -- `V₀` as a jet family on the first thickening
  have hJV0 : JetFam S (Icc (-(2 * η1)) (c + 2 * η1)) 3 (fun p u => bulkV0 F p.1 p.2 u) := by
    refine (hJV0E.restrict hE (uniqueDiffOn_Icc hlr1) hsub1).congr fun p hp u hu => ?_
    beta_reduce
    rw [bulkV0_eq, hderiv_eq p hp u (by linarith [hu.1, hsubJ η1 hη1pos le_rfl |>.2.1])
      (by linarith [hu.2, hsubJ η1 hη1pos le_rfl |>.2.2])]
  have hV0cd : ∀ p ∈ S, ∀ x, -(T / 16) < x → x < T →
      ContDiffAt ℝ ((3 : ℕ) : WithTop ℕ∞) (bulkV0 F p.1 p.2) x := fun p hp x h1 h2 =>
    V0fun_contDiffAt (n := 3) (pp := fun s _ => bulkP0Ext F p.1 s) (hYcd p hp x h1 h2)
      ((hPcd p hp x h1 h2).of_le (by exact_mod_cast (by norm_num : 3 ≤ 4)))
  obtain ⟨B1, hB1, hbV⟩ := bsb_of_jetFam hSc hlr1 hJV0 (fun p hp x hx =>
    hV0cd p hp x (by linarith [hx.1, hsubJ η1 hη1pos le_rfl |>.2.1]) (by linarith [hx.2, hsubJ η1 hη1pos le_rfl |>.2.2]))
  -- the final thickening
  set η : ℝ := min η1 (vlo / (4 * (B1 + 1))) with hηdef
  have hηpos : 0 < η := lt_min hη1pos (div_pos hvlo (by positivity))
  have hηη1 : η ≤ η1 := min_le_left _ _
  have hηvlo : η * (4 * (B1 + 1)) ≤ vlo := by
    have := min_le_right η1 (vlo / (4 * (B1 + 1)))
    rwa [le_div_iff₀ (by positivity)] at this
  obtain ⟨hsubη, hηa, hηb⟩ := hsubJ η hηpos hηη1
  have hlrη := hlr η hηpos
  have hUDη : UniqueDiffOn ℝ (Icc (-(2 * η)) (c + 2 * η)) := uniqueDiffOn_Icc hlrη
  have hV0bd : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, ∀ u ∈ Icc (-(2 * η)) (c + 2 * η),
      vlo / 2 ≤ bulkV0 F μ X u ∧ bulkV0 F μ X u ≤ vhi + vlo := by
    intro μ hμ X hX u hu
    have hp : (μ, X) ∈ S := ⟨hμ, hX⟩
    have hpos : ∀ v ∈ Icc 0 (c + σ / 2), vlo ≤ bulkV0 F μ X v ∧ bulkV0 F μ X v ≤ vhi := fun v hv =>
      hVb (T := c + σ / 2) (by linarith [hgeom.2.1]) (by linarith) μ hμ X hX (bulkWeberYExt F μ X)
        (fun w hw => (hYcd (μ, X) hp w (by linarith [hw.1]) (by linarith [hw.2])).of_le
          (by exact_mod_cast (by norm_num : 1 ≤ 4)))
        (fun w hw => hestenes4_of_nonneg _ hw.1) (fun s _ => bulkP0Ext F μ s)
        (fun w hw => hestenes4_of_nonneg _ hw.1) v hv
    rcases le_or_gt 0 u with hu0 | hu0
    · have := hpos u ⟨hu0, by linarith [hu.2]⟩
      constructor <;> linarith [this.1, this.2]
    · have hsubu : Icc u 0 ⊆ Icc (-(2 * η1)) (c + 2 * η1) := fun x hx =>
        ⟨by linarith [hx.1, hu.1], by linarith [hx.2]⟩
      have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (f := bulkV0 F μ X) (s := Icc u 0)
        (C := B1) (x := u) (y := 0)
        (fun x hx => (hV0cd (μ, X) hp x (by linarith [hx.1, hsubJ η1 hη1pos le_rfl |>.2.1, hu.1])
          (by linarith [hx.2])).differentiableAt (by norm_num))
        (fun x hx => by
          have := (hbV (μ, X) hp).2 1 (by norm_num) x (hsubu hx)
          simpa using this)
        (convex_Icc u 0) ⟨le_rfl, hu0.le⟩ ⟨hu0.le, le_rfl⟩
      have h0 := hpos 0 ⟨le_rfl, by linarith⟩
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hlip
      have hl := abs_le.mp hlip
      have hB2 : B1 * |0 - u| ≤ vlo / 2 := by
        have : |0 - u| ≤ 2 * η := by rw [zero_sub, abs_neg, abs_of_neg hu0]; linarith [hu.1]
        nlinarith [mul_le_mul_of_nonneg_left this hB1]
      constructor <;> linarith [h0.1, h0.2, hl.1, hl.2]
  -- the bounds
  obtain ⟨BY, hBY0, hBYb⟩ := hBY η hηpos hηη1
  obtain ⟨BP, hBP0, hBPb⟩ := hBP η hηpos hηη1
  -- `g₀`
  have hJV0η : JetFam S (Icc (-(2 * η)) (c + 2 * η)) 3 (fun p u => bulkV0 F p.1 p.2 u) :=
    hJV0.restrict (uniqueDiffOn_Icc hlr1) hUDη (hη1sub η hηpos hηη1)
  have hJG0 : JetFam S (Icc (-(2 * η)) (c + 2 * η)) 3 (fun p u => bulkG0 F p.1 p.2 u) := by
    let Θ : (Fin 1 → ℝ) → ℝ := fun z => Real.sqrt (1 / z 0)
    let W : Set (Fin 1 → ℝ) := {z | 0 < z 0}
    have hW : IsOpen W := isOpen_lt continuous_const (by fun_prop)
    have hΘ : ContDiffOn ℝ ((3 : ℕ) : WithTop ℕ∞) Θ W :=
      ContDiffOn.sqrt (contDiffOn_const.div (by fun_prop) (fun z hz => hz.ne'))
        (fun z hz => (one_div_pos.mpr hz).ne')
    let φ : Fin 1 → (Par × ℝ) → ℝ → ℝ := ![fun p u => bulkV0 F p.1 p.2 u]
    have hφ : ∀ i, JetFam S (Icc (-(2 * η)) (c + 2 * η)) 3 (φ i) := fun i => by
      fin_cases i; exact hJV0η
    have hmem : ∀ p ∈ S, ∀ u ∈ Icc (-(2 * η)) (c + 2 * η), (fun i => φ i p u) ∈ W := by
      intro p hp u hu
      show 0 < bulkV0 F p.1 p.2 u
      linarith [(hV0bd p.1 hp.1 p.2 hp.2 u hu).1]
    exact (JetFam.comp hUDη 3 hW hΘ hφ hmem).congr fun p _ u _ => rfl
  obtain ⟨BG, hBG0, hBGb⟩ := bsb_of_jetFam hSc hlrη hJG0 (fun p hp x hx => by
    have hx1 : -(T / 16) < x := by linarith [hx.1]
    have hx2 : x < T := by linarith [hx.2]
    have hb := hV0bd p.1 hp.1 p.2 hp.2 x hx
    have hne : bulkV0 F p.1 p.2 x ≠ 0 := (by linarith [hb.1, hvlo] : 0 < bulkV0 F p.1 p.2 x).ne'
    exact (contDiffAt_const.div (hV0cd p hp x hx1 hx2) hne).sqrt (one_div_ne_zero hne))
  -- `𝒬₀`
  have hJQ : JetFam S (Icc (-(2 * η)) (c + 2 * η)) 0 (fun p u => bulkQQ0 F p.1 p.2 u) := by
    refine (hJQE.restrict hE hUDη hsubη).congr fun p hp u hu => ?_
    beta_reduce
    rw [bulkQQ0, hderiv_eq p hp u (by linarith [hu.1]) (by linarith [hu.2])]
  obtain ⟨BQ, hBQ0, hBQb⟩ := bsb_of_jetFam hSc hlrη hJQ (fun p hp x hx => by
    have hx1 : -(T / 16) < x := by linarith [hx.1]
    have hx2 : x < T := by linarith [hx.2]
    exact ((hPcd p hp x hx1 hx2).of_le (by exact_mod_cast (by norm_num : 0 ≤ 4))).mul
      (weberLanger0_contDiffAt (n := 0) (hYcd p hp x hx1 hx2 |>.of_le (by exact_mod_cast (by norm_num : 1 ≤ 4)))))
  set Bf : ℝ := max (max BY BP) (max BG BQ) with hBf
  have hBf0 : 0 ≤ Bf := le_max_of_le_left (le_max_of_le_left hBY0)
  refine ⟨η, vlo, vhi + vlo, Bf, hηpos, by linarith [hη1a, hηη1], by linarith [hη1b, hηη1, hctop], hvlo, hBf0,
    fun μ hμ X hX u hu => ⟨(hV0bd μ hμ X hX u hu).1, (hV0bd μ hμ X hX u hu).2⟩,
    fun μ hμ X hX => (hBYb (μ, X) ⟨hμ, hX⟩).of_le (by simp [hBf]),
    fun μ hμ X hX => (hBPb (μ, X) ⟨hμ, hX⟩).of_le (by simp [hBf]),
    fun μ hμ X hX => (hBGb (μ, X) ⟨hμ, hX⟩).of_le (by simp [hBf]),
    fun μ hμ X hX u hu => ?_⟩
  have := (hBQb (μ, X) ⟨hμ, hX⟩).2 0 le_rfl u hu
  simp only [Function.iterate_zero, id_eq] at this
  exact this.trans (le_trans (le_max_right BG BQ) (le_max_right (max BY BP) (max BG BQ)))

/-- Pointwise `C^4` of the extended coordinate in the interior of its interval. -/
theorem bulkYExt_contDiffAt {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi c' c σ : ℝ}
    (hK : IsCompact K) (hhyp : HypOn F K) (hreg : PrincipalReg F K 5)
    (hband : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.bandLo μ < X ∧ X < F.bandHi μ)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L)
    (hoverlap : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X + σ ≤ c' ∧ c + σ < F.uPlus μ X)
    {μ : Par} (hμ : μ ∈ K) {X : ℝ} (hX : X ∈ Icc Jlo Jhi) {x : ℝ} (h1 : -((c + σ) / 16) < x) (h2 : x < c + σ) :
    ContDiffAt ℝ ((4 : ℕ) : WithTop ℕ∞) (bulkWeberYExt F μ X) x := by
  obtain ⟨cH, CY, M_Y, M_ext, -, -, -, -, -, -, -, -, -, -, -, -, hext⟩ :=
    exists_bulk_weber_coord_C4 hK hhyp hreg hband hgeom hoverlap
  exact (hext μ hμ X hX).1.contDiffAt (Icc_mem_nhds h1 h2)

/-- **The Langer symbol of the extended chart is `X - B₀`** on `[0, c + σ/2]` (`bulkWeber_langer`, `eq:eng-langer`). -/
theorem bulkQQ0_eq {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi c' c σ : ℝ}
    (hK : IsCompact K) (hhyp : HypOn F K) (hreg : PrincipalReg F K 5)
    (hband : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.bandLo μ < X ∧ X < F.bandHi μ)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L)
    (hoverlap : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X + σ ≤ c' ∧ c + σ < F.uPlus μ X)
    {μ : Par} (hμ : μ ∈ K) {X : ℝ} (hX : X ∈ Icc Jlo Jhi) {u : ℝ} (hu : u ∈ Icc 0 (c + σ / 2)) :
    bulkQQ0 F μ X u = X - F.B 0 μ u := by
  have hσ : 0 < σ := hgeom.2.2.1
  have hl := bulkWeber_langer hK hhyp (principalReg_mono hreg (by norm_num : 4 ≤ 5)) hband hgeom hoverlap
    (T := c + σ / 2) (by linarith [hgeom.2.1]) (by linarith) hμ hX (Yb := bulkWeberYExt F μ X)
    (fun w hw => (bulkYExt_contDiffAt hK hhyp hreg hband hgeom hoverlap hμ hX (by linarith [hw.1, hgeom.1, hgeom.2.1])
      (by linarith [hw.2])).of_le (by exact_mod_cast (by norm_num : 1 ≤ 4)))
    (fun w hw => hestenes4_of_nonneg _ hw.1) u hu
  rw [weberPiP_add_weberPiM_zero] at hl
  rw [← hl, bulkQQ0, bulkP0Ext, hestenes4_of_nonneg _ hu.1, bulkP0]

/-- Pointwise `C^4` of the extended `P₀` in the interior of its interval. -/
theorem bulkP0Ext_contDiffAt {F : SymbolFamily Par} {K : Set Par} {c σ : ℝ}
    (hhyp : HypOn F K) (hreg : PrincipalReg F K 5) (hc : 0 < c) (hσ : 0 < σ) (hcs : c + σ < F.L)
    {μ : Par} (hμ : μ ∈ K) {x : ℝ} (h1 : -((c + σ) / 16) < x) (h2 : x < c + σ) :
    ContDiffAt ℝ ((4 : ℕ) : WithTop ℕ∞) (bulkP0Ext F μ) x := by
  have hctop : 0 < c + σ := by linarith
  have hJ := (bulkP0_jetFam (Jlo := (0 : ℝ)) (Jhi := 0) hhyp hreg hctop hcs).mono_order
    (show 4 ≤ 5 by norm_num)
  have hJx := jetFam_hestenes4 hctop hJ
  exact (hJx.1 (μ, 0) ⟨hμ, by simp⟩).contDiffAt (Icc_mem_nhds h1 h2)

end Jets

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.bulk_uniform_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bulk_uniform_data

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.bulkQQ0_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bulkQQ0_eq

end FormalResearch.JacobiEigenvectors.Charts
