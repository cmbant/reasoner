module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.WeberCoordBulkC4Base

/-!
# Paper J, Phase III P2a: the turn collar is `C^4` with jointly continuous jets

On the turn collar `|u - u_-| < x0` the coordinate is `Y = 2 ρ + (u - u_-) η(u - u_-)` where `η` solves
`Lfun x ρ η = Rfun q u_- ρ x` (`eq:smo-SWC.15`).  With `x = u - u_-(μ, X)` as the variable, the right side is
`A(u) = 2 ∫_0^1 t² D̂(u_- + t² (u - u_-)) dt` with `D̂ = PhiH(x, ρ, q_1)` and the Hadamard quotient
`q_1(v) = ∫_0^1 q'(u_- + t (v - u_-)) dt` (`eq:smo-SWC.4`).  Under `PrincipalReg F K 5` the symbol `q` has jets of
order `5`, so `q'`, `q_1`, `D̂`, `A` have jets of order `4` (the Hadamard quotient loses one derivative), and
the implicit bootstrap `JetFam.implicit` upgrades `η` and hence `Y` to jets of order `4`
(`lem:smo-budget` (b)).
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology MeasureTheory
open FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.TheoremA

section Turn

variable {Par : Type*} [TopologicalSpace Par]

/-- `PrincipalReg` is monotone in the order. -/
lemma principalReg_mono {F : SymbolFamily Par} {K : Set Par} {r s : ℕ} (h : PrincipalReg F K r)
    (hs : s ≤ r) : PrincipalReg F K s :=
  ⟨⟨fun μ hμ => (h.1.1 μ hμ).of_le (by exact_mod_cast hs), fun i hi => h.1.2 i (hi.trans hs)⟩,
   ⟨fun μ hμ => (h.2.1 μ hμ).of_le (by exact_mod_cast hs), fun i hi => h.2.2 i (hi.trans hs)⟩⟩

/-- The Hadamard quotient `q_1(v) = ∫_0^1 q'(u_- + t (v - u_-)) dt`, with `q'` taken within `I`. -/
def bulkQ1 (F : SymbolFamily Par) (I : Set ℝ) (p : Par × ℝ) (v : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, t ^ 0 *
    derivWithin (bulkQRaw F p.1 p.2) I (F.uMinus p.1 p.2 + t ^ 1 * (v - F.uMinus p.1 p.2))

/-- `D̂(v) = PhiH(v - u_-, ρ, q_1(v))`. -/
def bulkDhat (F : SymbolFamily Par) (I : Set ℝ) (p : Par × ℝ) (v : ℝ) : ℝ :=
  PhiH (v - F.uMinus p.1 p.2) (bulkRho F p.1 p.2) (bulkQ1 F I p v)

/-- `Â(u) = 2 ∫_0^1 t² D̂(u_- + t² (u - u_-)) dt`, the right side of `eq:smo-SWC.15` in the variable `u`. -/
def bulkRhat (F : SymbolFamily Par) (I : Set ℝ) (p : Par × ℝ) (u : ℝ) : ℝ :=
  2 * ∫ t in (0 : ℝ)..1, t ^ 2 * bulkDhat F I p (F.uMinus p.1 p.2 + t ^ 2 * (u - F.uMinus p.1 p.2))

/-- The turn model `Lfun` as a function on `Fin 3 → ℝ`. -/
def ΦL (z : Fin 3 → ℝ) : ℝ := Lfun (z 0) (z 1) (z 2)

/-- The open region `Ω_H` as a subset of `Fin 3 → ℝ`. -/
def WL : Set (Fin 3 → ℝ) := {z | ((z 0, z 1, z 2) : ℝ × ℝ × ℝ) ∈ omegaH}

lemma contDiff_triple (n : ℕ) : ContDiff ℝ n (fun z : Fin 3 → ℝ => ((z 0, z 1, z 2) : ℝ × ℝ × ℝ)) := by
  have h0 : ContDiff ℝ n (fun z : Fin 3 → ℝ => z 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).contDiff
  have h1 : ContDiff ℝ n (fun z : Fin 3 → ℝ => z 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).contDiff
  have h2 : ContDiff ℝ n (fun z : Fin 3 → ℝ => z 2) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).contDiff
  exact h0.prodMk (h1.prodMk h2)

lemma isOpen_WL : IsOpen WL := isOpen_omegaH.preimage (contDiff_triple 0).continuous

lemma ΦL_contDiffOn (n : ℕ) : ContDiffOn ℝ n ΦL WL :=
  (Lfun_contDiffOn n).comp (contDiff_triple n).contDiffOn (fun _ hz => hz)

lemma PhiH_triple_contDiffOn (n : ℕ) :
    ContDiffOn ℝ n (fun z : Fin 3 → ℝ => PhiH (z 0) (z 1) (z 2)) WL :=
  (PhiH_contDiffOn n).comp (contDiff_triple n).contDiffOn (fun _ hz => hz)

lemma fderiv_ΦL_two {a b c : ℝ} (hmem : (![a, b, c] : Fin 3 → ℝ) ∈ WL) :
    fderiv ℝ ΦL ![a, b, c] (Pi.single 2 1) = (1 / 2) * Real.sqrt (Hfac a b c) := by
  have hdΦ : DifferentiableAt ℝ ΦL ![a, b, c] :=
    ((ΦL_contDiffOn 1).contDiffAt (isOpen_WL.mem_nhds hmem)).differentiableAt one_ne_zero
  exact fderiv_pi_single_two hdΦ (hasDerivAt_Lfun_eta a b c)

lemma Hfac_pos_of_mem_WL {a b c : ℝ} (hmem : (![a, b, c] : Fin 3 → ℝ) ∈ WL) : 0 < Hfac a b c := by
  have := hmem 1 ⟨zero_le_one, le_rfl⟩
  simpa using this

/-- Comparison: for `z` in a window `[α, β) ⊆ [0, c + σ)`, the derivative of the Hestenes extension is the
derivative of the raw symbol within the window. -/
lemma deriv_bulkQExt_eq {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi c' c σ : ℝ}
    (hhyp : HypOn F K) (hreg : PrincipalReg F K 4)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L) {μ : Par} (hμ : μ ∈ K) {X : ℝ}
    (hX : X ∈ Icc Jlo Jhi) {α β : ℝ} (hα : 0 ≤ α) (hβ : β ≤ c + σ) {z : ℝ} (hz : z ∈ Ico α β) :
    deriv (bulkQExt F μ X) z = derivWithin (bulkQRaw F μ X) (Ico α β) z := by
  have ⟨_, hExt_cd, _⟩ := bulkQExt_reg (Jlo := Jlo) (Jhi := Jhi) hhyp hreg hgeom
  have hT : 0 < c + σ := by linarith [hgeom.1, hgeom.2.1, hgeom.2.2.1]
  have hz0 : 0 ≤ z := hα.trans hz.1
  have hzT : z < c + σ := lt_of_lt_of_le hz.2 hβ
  have hcd : ContDiffAt ℝ 4 (bulkQExt F μ X) z :=
    (hExt_cd μ hμ X hX).contDiffAt (Icc_mem_nhds (by linarith) hzT)
  have hd : HasDerivAt (bulkQExt F μ X) (deriv (bulkQExt F μ X) z) z :=
    (hcd.differentiableAt (by norm_num)).hasDerivAt
  have hw : HasDerivWithinAt (bulkQRaw F μ X) (deriv (bulkQExt F μ X) z) (Ico α β) z :=
    hd.hasDerivWithinAt.congr (fun v hv => (hestenes4_of_nonneg _ (hα.trans hv.1)).symm)
      (hestenes4_of_nonneg _ hz0).symm
  exact (hw.derivWithin (uniqueDiffOn_Ico α β z hz)).symm

variable {S : Set (Par × ℝ)} {F : SymbolFamily Par} {α β : ℝ}

lemma bulkQ1_jets (hαβ : α < β) (hq : JetFam S (Ico α β) 5 (fun p u => bulkQRaw F p.1 p.2 u))
    (ha : ContinuousOn (fun p : Par × ℝ => F.uMinus p.1 p.2) S)
    (haI : ∀ p ∈ S, F.uMinus p.1 p.2 ∈ Ico α β) :
    JetFam S (Ico α β) 4 (bulkQ1 F (Ico α β)) :=
  JetFam.integral hαβ ha haI (d := 1) le_rfl 4 0 (hq.deriv (uniqueDiffOn_Ico α β))

lemma bulkDhat_jets (hαβ : α < β) (hq : JetFam S (Ico α β) 5 (fun p u => bulkQRaw F p.1 p.2 u))
    (ha : ContinuousOn (fun p : Par × ℝ => F.uMinus p.1 p.2) S)
    (haI : ∀ p ∈ S, F.uMinus p.1 p.2 ∈ Ico α β)
    (hρ : ContinuousOn (fun p : Par × ℝ => bulkRho F p.1 p.2) S)
    (hmem : ∀ p ∈ S, ∀ v ∈ Ico α β, ∀ t ∈ Icc (0 : ℝ) 1,
      0 < Hfac (v - F.uMinus p.1 p.2) (bulkRho F p.1 p.2) (t * bulkQ1 F (Ico α β) p v)) :
    JetFam S (Ico α β) 4 (bulkDhat F (Ico α β)) := by
  have hJ := uniqueDiffOn_Ico α β
  have hq1 := bulkQ1_jets hαβ hq ha haI
  let φ : Fin 3 → (Par × ℝ) → ℝ → ℝ :=
    ![fun p v => v - F.uMinus p.1 p.2, fun p _ => bulkRho F p.1 p.2, bulkQ1 F (Ico α β)]
  have hφ : ∀ i, JetFam S (Ico α β) 4 (φ i) := by
    intro i; fin_cases i
    · exact (JetFam.id hJ 4).sub hJ (JetFam.const hJ ha 4)
    · exact JetFam.const hJ hρ 4
    · exact hq1
  exact JetFam.comp hJ 4 isOpen_WL (PhiH_triple_contDiffOn 4) hφ (fun p hp v hv t ht => hmem p hp v hv t ht)

lemma bulkRhat_jets (hαβ : α < β) (hq : JetFam S (Ico α β) 5 (fun p u => bulkQRaw F p.1 p.2 u))
    (ha : ContinuousOn (fun p : Par × ℝ => F.uMinus p.1 p.2) S)
    (haI : ∀ p ∈ S, F.uMinus p.1 p.2 ∈ Ico α β)
    (hρ : ContinuousOn (fun p : Par × ℝ => bulkRho F p.1 p.2) S)
    (hmem : ∀ p ∈ S, ∀ v ∈ Ico α β, ∀ t ∈ Icc (0 : ℝ) 1,
      0 < Hfac (v - F.uMinus p.1 p.2) (bulkRho F p.1 p.2) (t * bulkQ1 F (Ico α β) p v)) :
    JetFam S (Ico α β) 4 (bulkRhat F (Ico α β)) :=
  JetFam.mul (uniqueDiffOn_Ico α β) 4 (JetFam.const (uniqueDiffOn_Ico α β) (c := fun _ : Par × ℝ => (2 : ℝ))
    continuousOn_const 4)
    (JetFam.integral hαβ ha haI (d := 2) (by norm_num) 4 2 (bulkDhat_jets hαβ hq ha haI hρ hmem))

/-- **The turn collar is `C^4`.**  Near `u_-`, on `|u - u_-| < x0`, `Y` is a jet family of order `4` on windows
`Jloc`, given the turn chart `η` of `bulk_turn_local_eta_exists` and `PrincipalReg F K 5`
(`eq:smo-SWC.15`, `lem:smo-budget` (b)). -/
theorem bulk_turn_jets {K : Set Par} {Jlo Jhi c' c σ x0 cH1 : ℝ} {η : Par × ℝ → ℝ → ℝ}
    (hK : IsCompact K) (hhyp : HypOn F K) (hreg : PrincipalReg F K 5)
    (hband : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.bandLo μ < X ∧ X < F.bandHi μ)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L)
    (hoverlap : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X + σ ≤ c' ∧ c + σ < F.uPlus μ X)
    (hx0_pos : 0 < x0) (hx0_lt : x0 < min ((c + σ) / 32) (σ / 2)) (hcH1 : 0 < cH1)
    (hH_η : ∀ p ∈ K ×ˢ Icc Jlo Jhi, ∀ x ∈ Icc (-x0) x0, ∀ t ∈ Icc (0 : ℝ) 1,
      cH1 ≤ Hfac x (bulkRho F p.1 p.2) (t * η p x))
    (hH_q : ∀ p ∈ K ×ˢ Icc Jlo Jhi, ∀ x ∈ Icc (-x0) x0, ∀ t ∈ Icc (0 : ℝ) 1,
      cH1 ≤ Hfac x (bulkRho F p.1 p.2) (t * qHadamard (bulkQExt F p.1 p.2) (F.uMinus p.1 p.2) x))
    (hsol : ∀ p ∈ K ×ˢ Icc Jlo Jhi, ∀ x ∈ Icc (-x0) x0,
      Lfun x (bulkRho F p.1 p.2) (η p x) = Rfun (bulkQExt F p.1 p.2) (F.uMinus p.1 p.2) (bulkRho F p.1 p.2) x)
    (hη_c : ContinuousOn (fun q : (Par × ℝ) × ℝ => η q.1 q.2) ((K ×ˢ Icc Jlo Jhi) ×ˢ Icc (-x0) x0))
    (hη_cd : ∀ p ∈ K ×ˢ Icc Jlo Jhi, ContDiffOn ℝ 3 (η p) (Ioo (-x0) x0))
    (hglue : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, ∀ u ∈ Icc 0 (c + σ), |u - F.uMinus μ X| < x0 →
      bulkWeberY F μ X u = 2 * bulkRho F μ X + (u - F.uMinus μ X) * η (μ, X) (u - F.uMinus μ X)) :
    ∀ p0 ∈ K ×ˢ Icc Jlo Jhi, ∀ u0 ∈ Icc 0 (c + σ), |u0 - F.uMinus p0.1 p0.2| < x0 →
      ∃ ε > 0, ∃ S ∈ 𝓝[K ×ˢ Icc Jlo Jhi] p0,
        JetFam S (Jloc (c + σ) u0 ε) 4 (fun p u => bulkWeberY F p.1 p.2 u) := by
  intro p0 hp0 u0 hu0 hlt
  have hreg4 : PrincipalReg F K 4 := principalReg_mono hreg (by norm_num)
  have hreg2 : PrincipalReg F K 2 := principalReg_mono hreg (by norm_num)
  set P : Set (Par × ℝ) := K ×ˢ Icc Jlo Jhi with hP
  set T : ℝ := c + σ with hT
  have hTpos : 0 < T := by linarith [hgeom.1, hgeom.2.1, hgeom.2.2.1]
  have hx0σ : x0 < σ / 2 := lt_of_lt_of_le hx0_lt (min_le_right _ _)
  have hum_c : ContinuousOn (fun p : Par × ℝ => F.uMinus p.1 p.2) P :=
    bulk_uMinus_continuousOn hhyp hreg2 hband hgeom hoverlap
  have hrho_c : ContinuousOn (fun p : Par × ℝ => bulkRho F p.1 p.2) P :=
    (bulk_rho_and_turn_slope hK hhyp hreg4 hband hgeom hoverlap).2.1
  set a0 : ℝ := F.uMinus p0.1 p0.2 with ha0
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = x0 - |u0 - a0| := ⟨_, rfl⟩
  have hmpos : 0 < m := by rw [hm]; linarith
  have hmx : m ≤ x0 := by rw [hm]; linarith [abs_nonneg (u0 - a0)]
  have hu0a1 : u0 - a0 ≤ x0 - m := by rw [hm]; linarith [le_abs_self (u0 - a0)]
  have hu0a2 : a0 - u0 ≤ x0 - m := by rw [hm]; linarith [neg_le_abs (u0 - a0)]
  have ha0props := bulk_uMinus_props hhyp hreg2 hband hgeom hoverlap hp0.1 hp0.2
  have hov0 := hoverlap p0.1 hp0.1 p0.2 hp0.2
  have ha0T : a0 + x0 < T := by linarith [hov0.1, hgeom.2.1, hgeom.2.2.1]
  refine ⟨m / 8, by positivity, {p | p ∈ P ∧ F.uMinus p.1 p.2 ∈ Ioo (a0 - m / 4) (a0 + m / 4)}, ?_, ?_⟩
  · have hev : ∀ᶠ p in 𝓝[P] p0, F.uMinus p.1 p.2 ∈ Ioo (a0 - m / 4) (a0 + m / 4) :=
      (hum_c p0 hp0).eventually (Ioo_mem_nhds (by linarith) (by linarith))
    filter_upwards [self_mem_nhdsWithin, hev] with p hp1 hp2 using ⟨hp1, hp2⟩
  set S : Set (Par × ℝ) := {p | p ∈ P ∧ F.uMinus p.1 p.2 ∈ Ioo (a0 - m / 4) (a0 + m / 4)} with hS
  have hSP : S ⊆ P := fun p hp => hp.1
  -- the window `I = [α, β)` containing every `u_-(p)`, `p ∈ S`, and all relevant `u`
  set α : ℝ := max 0 (a0 - x0 + m / 4) with hα
  set β : ℝ := a0 + x0 - m / 4 with hβ
  have hα0 : 0 ≤ α := le_max_left _ _
  have hαβ : α < β := by
    refine max_lt (by linarith [ha0props.1]) (by linarith)
  have hβT : β ≤ T := by linarith
  set I : Set ℝ := Ico α β with hI
  have hIsub : I ⊆ Icc 0 T := fun v hv => ⟨hα0.trans hv.1, (hv.2.trans_le hβT).le⟩
  set J : Set ℝ := Jloc T u0 (m / 8) with hJdef
  have hJ : UniqueDiffOn ℝ J := uniqueDiffOn_Jloc hTpos hu0 (by positivity)
  have hJsub : J ⊆ Icc 0 T := Jloc_subset T u0 (m / 8)
  have hJI : J ⊆ I := by
    intro u hu
    rw [hJdef, Jloc_eq] at hu
    refine ⟨max_le hu.1.1 ?_, ?_⟩
    · linarith [hu.2.1]
    · linarith [hu.2.2]
  -- facts for `p ∈ S`
  have hpa : ∀ p ∈ S, F.uMinus p.1 p.2 ∈ I := by
    intro p hp
    have h0 := (bulk_uMinus_props hhyp hreg2 hband hgeom hoverlap hp.1.1 hp.1.2).1
    exact ⟨max_le h0 (by linarith [hp.2.1]), by linarith [hp.2.2]⟩
  have hdist : ∀ p ∈ S, ∀ v ∈ I, v - F.uMinus p.1 p.2 ∈ Ioo (-x0) x0 := by
    intro p hp v hv
    constructor
    · have := (le_max_right 0 (a0 - x0 + m / 4)).trans hv.1
      linarith [hp.2.2]
    · linarith [hv.2, hp.2.1]
  have hdistJ : ∀ p ∈ S, ∀ u ∈ J, u - F.uMinus p.1 p.2 ∈ Icc (-x0) x0 := fun p hp u hu =>
    Ioo_subset_Icc_self (hdist p hp u (hJI hu))
  -- jets of the raw symbol on the window
  have hq5 : JetFam S I 5 (fun p u => bulkQRaw F p.1 p.2 u) :=
    ((bulkQRaw_jets (Jlo := Jlo) (Jhi := Jhi) (r := 5) hhyp hreg hgeom).mono_set hSP).restrict
      (uniqueDiffOn_Icc hTpos) (uniqueDiffOn_Ico α β) hIsub
  have hum_S : ContinuousOn (fun p : Par × ℝ => F.uMinus p.1 p.2) S := hum_c.mono hSP
  have hrho_S : ContinuousOn (fun p : Par × ℝ => bulkRho F p.1 p.2) S := hrho_c.mono hSP
  -- `q_1` is the Hadamard quotient
  have hpath : ∀ p ∈ S, ∀ v ∈ I, ∀ t ∈ Icc (0 : ℝ) 1, F.uMinus p.1 p.2 + t * (v - F.uMinus p.1 p.2) ∈ I := by
    intro p hp v hv t ht
    have := (convex_Ico α β).add_smul_sub_mem (hpa p hp) hv ht
    simpa only [smul_eq_mul] using this
  have hq1eq : ∀ p ∈ S, ∀ v ∈ I, bulkQ1 F I p v =
      qHadamard (bulkQExt F p.1 p.2) (F.uMinus p.1 p.2) (v - F.uMinus p.1 p.2) := by
    intro p hp v hv
    unfold bulkQ1 qHadamard
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    rw [pow_zero, one_mul, pow_one,
      deriv_bulkQExt_eq hhyp hreg4 hgeom hp.1.1 hp.1.2 hα0 hβT (hpath p hp v hv t ht)]
  have hmemD : ∀ p ∈ S, ∀ v ∈ I, ∀ t ∈ Icc (0 : ℝ) 1,
      0 < Hfac (v - F.uMinus p.1 p.2) (bulkRho F p.1 p.2) (t * bulkQ1 F I p v) := by
    intro p hp v hv t ht
    rw [hq1eq p hp v hv]
    have := hH_q p (hSP hp) (v - F.uMinus p.1 p.2) (Ioo_subset_Icc_self (hdist p hp v hv)) t ht
    linarith
  have hA0 : JetFam S I 4 (bulkRhat F I) := bulkRhat_jets hαβ hq5 hum_S hpa hrho_S hmemD
  have hA : JetFam S J 4 (bulkRhat F I) := hA0.restrict (uniqueDiffOn_Ico α β) hJ hJI
  -- `Â` is the right side of `eq:smo-SWC.15`
  have hAeq : ∀ p ∈ S, ∀ u ∈ I, bulkRhat F I p u =
      Rfun (bulkQExt F p.1 p.2) (F.uMinus p.1 p.2) (bulkRho F p.1 p.2) (u - F.uMinus p.1 p.2) := by
    intro p hp u hu
    unfold bulkRhat Rfun
    congr 1
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    congr 1
    have hw : F.uMinus p.1 p.2 + t ^ 2 * (u - F.uMinus p.1 p.2) ∈ I := by
      have := (convex_Ico α β).add_smul_sub_mem (hpa p hp) hu
        (⟨sq_nonneg t, pow_le_one₀ ht.1 ht.2⟩ : t ^ 2 ∈ Icc (0 : ℝ) 1)
      simpa only [smul_eq_mul] using this
    unfold bulkDhat
    rw [hq1eq p hp _ hw]
    have e : F.uMinus p.1 p.2 + t ^ 2 * (u - F.uMinus p.1 p.2) - F.uMinus p.1 p.2 =
        t ^ 2 * (u - F.uMinus p.1 p.2) := by ring
    rw [e]
    rfl
  -- the unknown `y(u) = η(u - u_-)`
  have hy1 : ∀ p ∈ S, ContDiffOn ℝ 1 (fun u => η p (u - F.uMinus p.1 p.2)) J := by
    intro p hp
    refine ((hη_cd p (hSP hp)).of_le (by norm_num)).comp
      (contDiffOn_id.sub contDiffOn_const) (fun u hu => hdist p hp u (hJI hu))
  have hy0 : JetFam S J 0 (fun p u => η p (u - F.uMinus p.1 p.2)) := by
    refine ⟨fun p hp => contDiffOn_zero.mpr (hy1 p hp).continuousOn, fun j hj => ?_⟩
    have : j = 0 := by omega
    subst this
    simp only [iteratedDerivWithin_zero]
    have hpair : ContinuousOn (fun w : (Par × ℝ) × ℝ => (w.1, w.2 - F.uMinus w.1.1 w.1.2)) (S ×ˢ J) :=
      continuousOn_fst.prodMk (continuousOn_snd.sub
        (hum_S.comp continuousOn_fst (fun (w : (Par × ℝ) × ℝ) (hw : w ∈ S ×ˢ J) => hw.1)))
    exact hη_c.comp hpair (fun w hw => ⟨hSP hw.1, hdistJ w.1 hw.1 w.2 hw.2⟩)
  have hmem : ∀ p ∈ S, ∀ u ∈ J,
      (![u - (fun p : Par × ℝ => F.uMinus p.1 p.2) p, (fun p : Par × ℝ => bulkRho F p.1 p.2) p,
        η p (u - F.uMinus p.1 p.2)] : Fin 3 → ℝ) ∈ WL := by
    intro p hp u hu t ht
    have := hH_η p (hSP hp) _ (hdistJ p hp u hu) t ht
    show 0 < Hfac (u - F.uMinus p.1 p.2) (bulkRho F p.1 p.2) (t * η p (u - F.uMinus p.1 p.2))
    linarith
  have heq : ∀ p ∈ S, ∀ u ∈ J,
      ΦL ![u - (fun p : Par × ℝ => F.uMinus p.1 p.2) p, (fun p : Par × ℝ => bulkRho F p.1 p.2) p,
        η p (u - F.uMinus p.1 p.2)] = bulkRhat F I p u := by
    intro p hp u hu
    rw [hAeq p hp u (hJI hu)]
    exact hsol p (hSP hp) _ (hdistJ p hp u hu)
  have hne : ∀ p ∈ S, ∀ u ∈ J,
      fderiv ℝ ΦL ![u - (fun p : Par × ℝ => F.uMinus p.1 p.2) p, (fun p : Par × ℝ => bulkRho F p.1 p.2) p,
        η p (u - F.uMinus p.1 p.2)] (Pi.single 2 1) ≠ 0 := by
    intro p hp u hu
    have hm := hmem p hp u hu
    rw [fderiv_ΦL_two hm]
    have := Real.sqrt_pos.mpr (Hfac_pos_of_mem_WL hm)
    intro h; linarith
  have hy : JetFam S J 4 (fun p u => η p (u - F.uMinus p.1 p.2)) :=
    JetFam.implicit (N := 4) (Φ := ΦL) (W := WL) (A := bulkRhat F I)
      (y := fun (p : Par × ℝ) (u : ℝ) => η p (u - F.uMinus p.1 p.2)) hJ isOpen_WL (ΦL_contDiffOn 5)
      (s := fun p : Par × ℝ => F.uMinus p.1 p.2) (ρ := fun p : Par × ℝ => bulkRho F p.1 p.2)
      hum_S hrho_S hA hy1 hy0 hmem heq hne
  -- `Y = 2 ρ + (u - u_-) η`
  have hYjet : JetFam S J 4 (fun p u => 2 * bulkRho F p.1 p.2 + (u - F.uMinus p.1 p.2) *
      η p (u - F.uMinus p.1 p.2)) :=
    (JetFam.const hJ (c := fun p : Par × ℝ => 2 * bulkRho F p.1 p.2)
      (continuousOn_const.mul hrho_S) 4).add hJ
      (JetFam.mul hJ 4 ((JetFam.id hJ 4).sub hJ (JetFam.const hJ hum_S 4)) hy)
  refine hYjet.congr fun p hp u hu => ?_
  exact (hglue p.1 (hSP hp).1 p.2 (hSP hp).2 u (hJsub hu) (abs_lt.mpr (hdist p hp u (hJI hu)))).symm

end Turn

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.bulk_turn_jets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bulk_turn_jets

end FormalResearch.JacobiEigenvectors.Charts
