module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.BulkWeberChainCore
public import FormalResearch.JacobiEigenvectors.Charts.PCLadderBranches
public import FormalResearch.JacobiEigenvectors.Charts.SoftEdgeCore
public import FormalResearch.JacobiEigenvectors.TheoremA.SoftWeights

/-!
# Paper J, charts (Phase III, soft S1): the three-patch soft-edge chain skeleton (`m = 1`, `q = 2`)

Source: `charts.tex` `thm:cha-PC`, `lem:cha-PCenv`, `lem:cha-weber-ladder`, `lem:cha-weber-env`;
`thmA.tex` `prop:tha-W2`; `app_thmA.tex` Steps 1--3.

* `pcPP`: the canonical interior PC bond symbol `P_h(s) = √(s (L - s) G_h(s))` on `[0, L]` at `h = step N`,
  lattice-exact (`pcPP_lattice`).
* `softJ2`: the switch bond `j_2` with `Z_{j_2} ≤ 0 < Z_{j_2 + 1}` (`softJ2_spec`).
* `softRho`: the odd-order defect weights `ρ = ρ̃ = 1` on patch 1 (`k ≤ j_1`) and
  `ρ = ρ̃ = |ζ_k^2 - 4 μ̃| + |ζ_k| + h` on patches 2--3 (`k > j_1`, `app:cha-PC`).
* `softChain`: the three-patch `LadderData` of the soft edge at `m = 1, q = 2` (patch 1 = Weber patch of
  `chainW`, patch 2 = `pcMinus`, patch 3 = `pcSwap`; `AA = g0W / g0PC`, `BB = 0`).
* `SymplecticLadder.rescale`: reciprocal rescaling `(λ⁻¹, λ)` preserves `SymplecticLadder`.
* `SoftDefectInputs`: the defect/corrector fields of `chainW` and `softChain` (`cas_lb`, `defect0`, `defect1`,
  `A_bd`, `B_bd`) that need the corrector analysis.
* `softChain_W_mono` (`CE = 1`) and `softChain_preValid`: every field of `PreValid` for
  `(softChain ...).rescale1 lam` other than the defect inputs and `env` (the envelope rows are proved in
  `Charts/SoftEdgeChainEnv.lean`).
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.Engine

/-! ### Canonical PC bond symbol -/

/-- The canonical interior PC bond symbol `P_h(s) = √(s (L - s) G_h(s))` at `h = step N`, `s ∈ [0, L]`.
Since `dd = 1` on the PC patches, `P_h(s_k) · 1 = a_k` identically on the lattice (including `k = -1`). -/
def pcPP {Par : Type*} (F : SymbolFamily Par) (μ : Par) (N : ℕ) (s h' : ℝ) : ℝ :=
  if h' = F.step N ∧ 0 ≤ s ∧ s ≤ F.L then Real.sqrt (s * (F.L - s) * F.Gh μ h' s) else 0

lemma pcPP_lattice {Par : Type*} (F : SymbolFamily Par) (μ : Par) (N : ℕ) {k : ℤ}
    (hk : -1 ≤ k) (hkN : k < (N : ℤ)) :
    pcPP F μ N (((k : ℝ) + 1) * F.step N) (F.step N) = F.bondA μ N k := by
  have hh : 0 < F.step N := FormalResearch.JB.stepSize_pos F.L_pos N
  have hk1 : (0 : ℝ) ≤ (k : ℝ) + 1 := by
    have : (-1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hL : F.L = ((N : ℝ) + 1) * F.step N := by
    unfold SymbolFamily.step FormalResearch.JB.stepSize; field_simp
  have hkN' : ((k : ℝ) + 1) * F.step N ≤ F.L := by
    have : (k : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast (by omega : k + 1 ≤ (N : ℤ) + 1)
    rw [hL]; exact mul_le_mul_of_nonneg_right this hh.le
  have hcond : F.step N = F.step N ∧ 0 ≤ ((k : ℝ) + 1) * F.step N ∧ ((k : ℝ) + 1) * F.step N ≤ F.L :=
    ⟨rfl, by positivity, hkN'⟩
  simp only [pcPP, hcond, and_self, ↓reduceIte]
  rcases hk.eq_or_lt with rfl | hk0
  · simp [SymbolFamily.bondA]
  · have hk0' : 0 ≤ k := by omega
    unfold SymbolFamily.bondA SymbolFamily.entryE sNode
    simp only [hk0', hkN, and_self, ↓reduceIte]

/-! ### Switch bond `j_2`, odd-order defect weights `ρ`, and the three-patch soft chain -/

/-- The candidate set of collar rows `j_1 + 1 ≤ k ≤ N_R` where `ζ(u_k - u_c) ≤ 0`. -/
def softJ2Set (ζf : ℝ → ℝ) (uc η h : ℝ) : Finset ℤ :=
  (Finset.Icc (weberNR (uc - η) h + 1) (weberNR (uc + 2 * η) h)).filter (fun k => ζf (uNode h k - uc) ≤ 0)

/-- The switch bond `j_2`: the largest row in `[j_1 + 1, N_R]` with `ζ(u_k - u_c) ≤ 0` (so `Z_{j_2} ≤ 0 < Z_{j_2 + 1}`). -/
def softJ2 (ζf : ℝ → ℝ) (uc η h : ℝ) : ℤ :=
  if hne : (softJ2Set ζf uc η h).Nonempty then (softJ2Set ζf uc η h).max' hne else weberNR (uc - η) h + 1

/-- The odd-order defect weight `ρ_k = ρ̃_k` (`app_engine.tex`, `app:cha-PC`): `1` on patch 1 (`k ≤ j_1`),
`|ζ(u_k - u_c)^2 - 4 μ̃| + |ζ(u_k - u_c)| + h` on patches 2--3 (`k > j_1`). -/
def softRho (ζf : ℝ → ℝ) (uc μtilde h : ℝ) (j1 k : ℤ) : ℝ :=
  if k ≤ j1 then 1 else |ζf (uNode h k - uc) ^ 2 - 4 * μtilde| + |ζf (uNode h k - uc)| + h

/-- **The three-patch soft-edge chain at `m = 1`, `q = 2`** (`thm:cha-PC`, `prop:tha-W2` Step 3):
* Patch 1 (`0 .. j_1`): the Weber patch of `chainW` (`Y`, `g0W`, `weberPP`, `weberQQ`, `E_Web / λ`, `M_Web`, `ρ = 1`);
* Patch 2 (`j_1 .. j_2`): the PC `-` pair `pcMinus` (`ζ`, `μ_0 + h^2 μ_2`, `g0PC`, `pcPP`, `weberQQ`, `E_-`, `M_bal`, `ρ = softRho`);
* Patch 3 (`j_2 .. N_R`): the PC swapped pair `pcSwap` (same ladder and corrector row as patch 2; weight `E_swap`). -/
def softChain {Par : Type*} (F : SymbolFamily Par) (uc η : ℝ) (Yf g0W : ℝ → ℝ)
    (ζf : ℝ → ℝ) (muS : ℕ → ℝ) (g0PC : ℝ → ℝ) (μ : Par) (X : ℝ) (N : ℕ) : LadderData :=
  let h := F.step N
  let j1 := weberNR (uc - η) h
  let j2 := softJ2 ζf uc η h
  let nr := weberNR (uc + 2 * η) h
  let μh := muEvenPoly muS 2
  let a := -(μh h / h)
  let lam := softLamVal h j1 (Yf (uNode h j1)) a (ζf (uNode h j1 - uc))
  { P := 3
    NR := nr
    s0 := 0
    jj := fun p => if p = 0 then 0 else if p = 1 then j1 else if p = 2 then j2 else nr - 1
    A := F.bondA μ N
    Q := F.diagQ μ N X
    dd := fun p => if p = 1 then ddWeb else ddPC
    d2 := fun p => if p = 1 then d2Web else d2PC
    pp := fun p => if p = 1 then weberPP F μ N else pcPP F μ N
    qq := fun _ => weberQQ F μ N X
    PiP := fun p => if p = 1 then weberPiP Yf else pcPiP (fun u => ζf (u - uc)) μh
    PiM := fun p => if p = 1 then weberPiM Yf else pcPiM (fun u => ζf (u - uc)) μh
    ω := fun p => if p = 1 then omegaWeb else Real.sqrt
    wf := fun p =>
      if p = 1 then wWeb Yf
      else if p = 2 then wPC (fun α a' => pcMinus pcU pcV a' α) (fun u => ζf (u - uc)) μh
      else wPC (fun α a' => pcSwap pcU pcV a' α) (fun u => ζf (u - uc)) μh
    AA := fun p => if p = 1 then (fun u _ => g0W u) else (fun u _ => g0PC (u - uc))
    BB := fun _ _ _ => 0
    ρ := softRho ζf uc (μh h) h j1
    ρt := softRho ζf uc (μh h) h j1
    W := fun k =>
      if k ≤ j1 then Ewell (-((k : ℝ) + 1 / 2)) |Yf (uNode h k) / Real.sqrt h| / lam
      else if k ≤ j2 then Eminus a (ζf (uNode h k - uc) / Real.sqrt h)
      else Eswap a (ζf (uNode h k - uc) / Real.sqrt h)
    M := fun k =>
      if k ≤ j1 then Mbal (-((k : ℝ) + 1 / 2)) (Yf (uNode h k) / Real.sqrt h)
      else Mbal a (ζf (uNode h k - uc) / Real.sqrt h) }

/-! ### Properties of `softJ2` and `softRho` -/

lemma softRho_pos {ζf : ℝ → ℝ} {uc μtilde h : ℝ} (hh : 0 < h) (j1 k : ℤ) :
    0 < softRho ζf uc μtilde h j1 k := by
  unfold softRho
  split_ifs
  · exact one_pos
  · linarith [abs_nonneg (ζf (uNode h k - uc) ^ 2 - 4 * μtilde), abs_nonneg (ζf (uNode h k - uc))]

/-- Specification of the switch bond `j_2 = softJ2`: once `h ≤ η / 4` and `ζ` is strictly negative on
`[-2 η, -η / 4]` and strictly positive on `[η / 4, 2 η]`, we have `j_1 < j_2`, `j_2 + 2 ≤ N_R`,
`ζ(u_{j_2} - u_c) ≤ 0 < ζ(u_{j_2 + 1} - u_c)`, and both `u_{j_2} - u_c` and `u_{j_2 + 1} - u_c`
lie in `[-2 η, 2 η]`. -/
lemma softJ2_spec {ζf : ℝ → ℝ} {uc η h : ℝ} (hh : 0 < h) (_hη : 0 < η) (hhη : h ≤ η / 4)
    (hneg : ∀ x ∈ Set.Icc (-(2 * η)) (-(η / 4)), ζf x < 0)
    (hpos : ∀ x ∈ Set.Icc (η / 4) (2 * η), 0 < ζf x) :
    let j1 := weberNR (uc - η) h
    let j2 := softJ2 ζf uc η h
    let nr := weberNR (uc + 2 * η) h
    j1 < j2 ∧ j2 + 2 ≤ nr ∧
      ζf (uNode h j2 - uc) ≤ 0 ∧ 0 < ζf (uNode h (j2 + 1) - uc) ∧
      |uNode h j2 - uc| ≤ 2 * η ∧ |uNode h (j2 + 1) - uc| ≤ 2 * η := by
  intro j1 j2 nr
  have hj1_le : uNode h j1 ≤ uc - η := uNode_weberNR_le hh
  have hj1_gt : uc - η < uNode h (j1 + 1) := lt_uNode_weberNR_succ hh
  have hnr_le : uNode h nr ≤ uc + 2 * η := uNode_weberNR_le hh
  have hnr_gt : uc + 2 * η < uNode h (nr + 1) := lt_uNode_weberNR_succ hh
  have hu_step : ∀ k : ℤ, uNode h (k + 1) = uNode h k + h := fun k => by
    unfold uNode; push_cast; ring
  have hj1_lt_nr : j1 + 1 ≤ nr := by
    have h1 : uNode h (j1 + 1) ≤ uc - η + h := by rw [hu_step]; linarith
    have h2 : uc + 2 * η - h < uNode h nr := by linarith [hu_step nr]
    have h3 : uNode h (j1 + 1) < uNode h nr := by linarith
    unfold uNode at h3
    have h4 : ((j1 + 1 : ℤ) : ℝ) < (nr : ℝ) := by nlinarith
    exact le_of_lt (by exact_mod_cast h4)
  have hj1_mem : j1 + 1 ∈ softJ2Set ζf uc η h := by
    rw [softJ2Set, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨le_rfl, hj1_lt_nr⟩, (hneg _ ⟨?_, ?_⟩).le⟩
    · linarith
    · rw [hu_step]; linarith
  have hne : (softJ2Set ζf uc η h).Nonempty := ⟨j1 + 1, hj1_mem⟩
  have hj2_eq : j2 = (softJ2Set ζf uc η h).max' hne := dite_eq_left hne
  have hj2_mem : j2 ∈ softJ2Set ζf uc η h := hj2_eq ▸ Finset.max'_mem _ hne
  rw [softJ2Set, Finset.mem_filter, Finset.mem_Icc] at hj2_mem
  have hj1_lt_j2 : j1 < j2 := by omega
  have hj2_zeta_le : ζf (uNode h j2 - uc) ≤ 0 := hj2_mem.2
  have hu_j2_le_nr : uNode h j2 ≤ uc + 2 * η := by
    have : (j2 : ℝ) ≤ (nr : ℝ) := by exact_mod_cast hj2_mem.1.2
    have : uNode h j2 ≤ uNode h nr := by unfold uNode; nlinarith
    linarith
  have hu_j2_lt_quarter : uNode h j2 - uc < η / 4 := by
    by_contra! hge
    have := hpos (uNode h j2 - uc) ⟨hge, by linarith⟩
    linarith
  have hj2_add2_le_nr : j2 + 2 ≤ nr := by
    have h1 : uNode h (j2 + 2) = uNode h j2 + 2 * h := by unfold uNode; push_cast; ring
    have h2 : uNode h (j2 + 2) < uNode h nr := by
      have : uc + 2 * η - h < uNode h nr := by linarith [hu_step nr]
      linarith
    unfold uNode at h2
    have h3 : ((j2 + 2 : ℤ) : ℝ) < (nr : ℝ) := by nlinarith
    exact le_of_lt (by exact_mod_cast h3)
  have hj2_succ_not_mem : j2 + 1 ∉ softJ2Set ζf uc η h := by
    intro hm
    have hle := Finset.le_max' (softJ2Set ζf uc η h) (j2 + 1) hm
    rw [← hj2_eq] at hle
    omega
  have hj2_succ_gt : 0 < ζf (uNode h (j2 + 1) - uc) := by
    by_contra! hle
    exact hj2_succ_not_mem (by rw [softJ2Set, Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨by omega, by omega⟩, hle⟩)
  have hu_j2_ge : uc - η < uNode h j2 := by
    have : ((j1 + 1 : ℤ) : ℝ) ≤ (j2 : ℝ) := by exact_mod_cast hj2_mem.1.1
    have : uNode h (j1 + 1) ≤ uNode h j2 := by unfold uNode; nlinarith
    linarith
  refine ⟨hj1_lt_j2, hj2_add2_le_nr, hj2_zeta_le, hj2_succ_gt, ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith
  · rw [hu_step, abs_le]; constructor <;> linarith

/-! ### Reciprocal rescaling preserves `SymplecticLadder` -/

/-- Reciprocal rescaling `(λ⁻¹, λ)` of the model pair preserves all axioms of `SymplecticLadder`. -/
lemma symplecticLadder_rescale {γ : ℝ} {dd d2 pp qq : ℝ → ℝ → ℝ} {PiP PiM : ℝ → ℝ → M2}
    {w : Fin 2 → ℝ → ℝ → V2} {ω : ℝ → ℝ} (L : SymplecticLadder γ dd d2 pp qq PiP PiM w ω)
    {lam : ℝ} (hlam : lam ≠ 0) :
    SymplecticLadder γ dd d2 pp qq PiP PiM (fun α u h => (if α = 0 then lam⁻¹ else lam) • w α u h) ω where
  wronsk := fun h hh j => by
    have h0 := L.wronsk h hh j
    simp only [colDet, Pi.smul_apply, smul_eq_mul, ↓reduceIte, Fin.one_eq_zero_iff] at h0 ⊢
    calc lam⁻¹ * w 0 (((j : ℝ) + γ) * h) h 0 * (lam * w 1 (((j : ℝ) + γ) * h) h 1) -
          lam⁻¹ * w 0 (((j : ℝ) + γ) * h) h 1 * (lam * w 1 (((j : ℝ) + γ) * h) h 0)
        = (lam⁻¹ * lam) * (w 0 (((j : ℝ) + γ) * h) h 0 * w 1 (((j : ℝ) + γ) * h) h 1 -
            w 0 (((j : ℝ) + γ) * h) h 1 * w 1 (((j : ℝ) + γ) * h) h 0) := by ring
      _ = ω h := by rw [inv_mul_cancel₀ hlam, one_mul, h0]
  wronsk_ne := L.wronsk_ne
  shift_up := fun α h hh j => by
    have h0 := L.shift_up α h hh j
    ext i
    fin_cases i
    · have hi := congrFun h0 0
      simp only [colMul, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue,
        Matrix.cons_val_zero] at hi ⊢
      linear_combination (if α = 0 then lam⁻¹ else lam) * hi
    · have hi := congrFun h0 1
      simp only [colMul, Pi.smul_apply, smul_eq_mul, Fin.mk_one, Fin.isValue,
        Matrix.cons_val_one, Matrix.cons_val_zero] at hi ⊢
      linear_combination (if α = 0 then lam⁻¹ else lam) * hi
  shift_dn := fun α h hh j hj => by
    have h0 := L.shift_dn α h hh j hj
    ext i
    fin_cases i
    · have hi := congrFun h0 0
      simp only [colMul, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue,
        Matrix.cons_val_zero] at hi ⊢
      linear_combination (if α = 0 then lam⁻¹ else lam) * hi
    · have hi := congrFun h0 1
      simp only [colMul, Pi.smul_apply, smul_eq_mul, Fin.mk_one, Fin.isValue,
        Matrix.cons_val_one, Matrix.cons_val_zero] at hi ⊢
      linear_combination (if α = 0 then lam⁻¹ else lam) * hi
  d2_up := L.d2_up
  d2_dn := L.d2_dn
  det_up := L.det_up
  det_dn := L.det_dn
  prod := L.prod
  par_D := L.par_D
  par_Pi := L.par_Pi

/-! ### Global weight monotonicity `W_mono` (`C_E = 1`) -/

/-- `Eswap a z` is non-decreasing for `0 ≤ z1 ≤ z2`. -/
lemma Eswap_mono (a : ℝ) {z1 z2 : ℝ} (h1 : 0 ≤ z1) (h12 : z1 ≤ z2) : Eswap a z1 ≤ Eswap a z2 := by
  have h2 : 0 ≤ z2 := le_trans h1 h12
  by_cases ha : a ≤ 0
  · simp only [Eswap, ha, ↓reduceIte, abs_of_nonneg h1, abs_of_nonneg h2]
    rw [inv_le_inv₀ (Ewell_pos a z1) (Ewell_pos a z2)]
    rw [Ewell_eq_exp a h1, Ewell_eq_exp a h2, Real.exp_le_exp]
    have hint := intervalIntegral.integral_add_adjacent_intervals
      ((gWell_cont a).intervalIntegrable (μ := MeasureTheory.volume) (2 * Real.sqrt |a|) z1)
      ((gWell_cont a).intervalIntegrable (μ := MeasureTheory.volume) z1 z2)
    have hnn : 0 ≤ ∫ t in z1..z2, gWell a t :=
      intervalIntegral.integral_nonneg h12 (fun t _ => gWell_nonneg a t)
    linarith
  · have ha' : 0 < a := not_le.mp ha
    simp only [Eswap, ha, ↓reduceIte, Ebar]
    rw [inv_le_inv₀ (Real.exp_pos _) (Real.exp_pos _), Real.exp_le_exp]
    have hint := intervalIntegral.integral_add_adjacent_intervals
      ((gBar_cont a).intervalIntegrable (μ := MeasureTheory.volume) 0 z1)
      ((gBar_cont a).intervalIntegrable (μ := MeasureTheory.volume) z1 z2)
    have hnn : 0 ≤ ∫ t in z1..z2, gBar a t :=
      intervalIntegral.integral_nonneg h12 (fun t _ => gBar_nonneg a t)
    change -∫ t in (0 : ℝ)..z2, gBar a t ≤ -∫ t in (0 : ℝ)..z1, gBar a t
    linarith

/-- Cross-patch monotonicity `Eminus a z1 ≤ Eswap a z2` for `z1 ≤ 0 < z2`. -/
lemma Eminus_le_Eswap (a : ℝ) {z1 z2 : ℝ} (h1 : z1 ≤ 0) (h2 : 0 ≤ z2) : Eminus a z1 ≤ Eswap a z2 :=
  (Eminus_le_one a h1).trans (Eswap_ge_one a h2)

/-- Soft-Weber weight monotonicity on `[0, u_c - η/2]` (`Y^2 ≥ 4u + cF`, `matchF_soft`). -/
lemma ewell_soft_mono {h cF Fstar uc η : ℝ} {Yf f : ℝ → ℝ} (hh : 0 < h)
    (hforb : ∀ u ∈ Set.Icc (0 : ℝ) (uc - η / 2), 4 * u + cF ≤ Yf u ^ 2 ∧ 0 < Yf u) (hcF : 0 < cF)
    (hmatch : ∀ u ∈ Set.Icc (0 : ℝ) (uc - η / 2),
      (∫ v in u..(Yf u ^ 2 / 4), arccoshR (Yf u / (2 * Real.sqrt v))) = Fstar + ∫ v in u..(uc - η / 2), f v)
    (hint : ∀ u ∈ Set.Ioc (0 : ℝ) (uc - η / 2), IntervalIntegrable f MeasureTheory.volume u (uc - η / 2))
    (hnn : ∀ v ∈ Set.Ioc (0 : ℝ) (uc - η / 2), 0 ≤ f v)
    {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ uc - η / 2) :
    Ewell (-(x / h)) |Yf x / Real.sqrt h| ≤ Ewell (-(y / h)) |Yf y / Real.sqrt h| := by
  have hs : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have hy0 : 0 < y := lt_of_lt_of_le hx hxy
  have hrep : ∀ u, 0 < u → u ≤ uc - η / 2 →
      Ewell (-(u / h)) |Yf u / Real.sqrt h| = Real.exp (-((Fstar + ∫ v in u..(uc - η / 2), f v) / h)) := by
    intro u hu0 hu2
    obtain ⟨h4, hYpos⟩ := hforb u ⟨hu0.le, hu2⟩
    have h4' : 4 * u ≤ Yf u ^ 2 := by linarith
    rw [abs_div, abs_of_pos hs, abs_of_pos hYpos, ewell_forb_eq hh hu0 hYpos h4']
    congr 2
    rw [← hmatch u ⟨hu0.le, hu2⟩, integral_arccoshR_eq_Fmod hu0.le hYpos h4']
  rw [hrep x hx (hxy.trans hy), hrep y hy0 hy]
  refine Real.exp_le_exp.mpr ?_
  have hsplit : (∫ v in x..(uc - η / 2), f v) = (∫ v in x..y, f v) + ∫ v in y..(uc - η / 2), f v :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((hint x ⟨hx, hxy.trans hy⟩).mono_set (by
        rw [Set.uIcc_of_le hxy, Set.uIcc_of_le (hxy.trans hy)]; exact Set.Icc_subset_Icc le_rfl hy))
      ((hint y ⟨hy0, hy⟩).mono_set (by rw [Set.uIcc_of_le hy]))).symm
  have hnn' : 0 ≤ ∫ v in x..y, f v :=
    intervalIntegral.integral_nonneg hxy (fun v hv => hnn v ⟨lt_of_lt_of_le hx hv.1, hv.2.trans hy⟩)
  rw [neg_le_neg_iff]
  exact div_le_div_of_nonneg_right (by linarith) hh.le

/-- **Global weight monotonicity (`C_E = 1`) for the three-patch `softChain`**. -/
lemma softChain_W_mono {Par : Type*} (F : SymbolFamily Par) {uc η cF Fstar : ℝ} {Yf g0W ζf g0PC f : ℝ → ℝ}
    {muS : ℕ → ℝ} {μ : Par} {X : ℝ} {N : ℕ}
    (hη : 0 < η) (hhη : F.step N ≤ η / 4) (hcF : 0 < cF)
    (hforb : ∀ u ∈ Set.Icc (0 : ℝ) (uc - η / 2), 4 * u + cF ≤ Yf u ^ 2 ∧ 0 < Yf u)
    (hmatch : ∀ u ∈ Set.Icc (0 : ℝ) (uc - η / 2),
      (∫ v in u..(Yf u ^ 2 / 4), arccoshR (Yf u / (2 * Real.sqrt v))) = Fstar + ∫ v in u..(uc - η / 2), f v)
    (hint : ∀ u ∈ Set.Ioc (0 : ℝ) (uc - η / 2), IntervalIntegrable f MeasureTheory.volume u (uc - η / 2))
    (hnn : ∀ v ∈ Set.Ioc (0 : ℝ) (uc - η / 2), 0 ≤ f v)
    (hζ_mono : MonotoneOn ζf (Set.Icc (-(2 * η)) (2 * η)))
    (hneg : ∀ x ∈ Set.Icc (-(2 * η)) (-(η / 4)), ζf x < 0)
    (hpos : ∀ x ∈ Set.Icc (η / 4) (2 * η), 0 < ζf x) :
    let D := softChain F uc η Yf g0W ζf muS g0PC μ X N
    ∀ k ∈ Finset.Icc (0 : ℤ) D.NR, ∀ j ∈ Finset.Icc (0 : ℤ) D.NR, k ≤ j → D.W k ≤ 1 * D.W j := by
  intro D k hk j hj hkj
  rw [one_mul]
  set h := F.step N
  have hh : 0 < h := FormalResearch.JB.stepSize_pos F.L_pos N
  have hs : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  set j1 := weberNR (uc - η) h
  set j2 := softJ2 ζf uc η h
  set nr := weberNR (uc + 2 * η) h
  set a := -(muEvenPoly muS 2 h / h)
  set lam := softLamVal h j1 (Yf (uNode h j1)) a (ζf (uNode h j1 - uc))
  have hlam_pos : 0 < lam := div_pos (Ewell_pos _ _) (Eminus_pos _ _)
  obtain ⟨hj12, hj2nr, hζj2_le, hζj2_gt, _, _⟩ := softJ2_spec (uc := uc) hh hη hhη hneg hpos
  have hu_mono : ∀ {p q : ℤ}, p ≤ q → uNode h p ≤ uNode h q := fun {p q} hpq => by
    unfold uNode
    have hle : (p : ℝ) ≤ q := by exact_mod_cast hpq
    nlinarith only [hle, hh]
  have hu_j1_le : uNode h j1 ≤ uc - η := uNode_weberNR_le hh
  have hu_j1_gt : uc - η < uNode h (j1 + 1) := lt_uNode_weberNR_succ hh
  have hu_nr_le : uNode h nr ≤ uc + 2 * η := uNode_weberNR_le hh
  have hnode_in : ∀ m : ℤ, j1 ≤ m → m ≤ nr → uNode h m - uc ∈ Set.Icc (-(2 * η)) (2 * η) := by
    intro m hm1 hm2
    have hstep : uNode h (j1 + 1) = uNode h j1 + h := by unfold uNode; push_cast; ring
    have h1 : uc - η - h < uNode h j1 := by linarith
    have h2 : uNode h j1 ≤ uNode h m := hu_mono hm1
    have h3 : uNode h m ≤ uNode h nr := hu_mono hm2
    exact ⟨by linarith, by linarith⟩
  have hZ_mono : ∀ {p q : ℤ}, j1 ≤ p → p ≤ q → q ≤ nr →
      ζf (uNode h p - uc) / Real.sqrt h ≤ ζf (uNode h q - uc) / Real.sqrt h := fun {p q} hp hpq hq =>
    div_le_div_of_nonneg_right
      (hζ_mono (hnode_in p hp (hpq.trans hq)) (hnode_in q (hp.trans hpq) hq) (by linarith [hu_mono hpq])) hs.le
  have hZ_le0 : ∀ {m : ℤ}, j1 ≤ m → m ≤ j2 → ζf (uNode h m - uc) / Real.sqrt h ≤ 0 := fun hm1 hm2 =>
    (hZ_mono hm1 hm2 (by omega)).trans (div_nonpos_of_nonpos_of_nonneg hζj2_le hs.le)
  have hZ_ge0 : ∀ {m : ℤ}, j2 < m → m ≤ nr → 0 ≤ ζf (uNode h m - uc) / Real.sqrt h := fun hm1 hm2 =>
    (div_nonneg hζj2_gt.le hs.le).trans (hZ_mono (by omega) (by omega) hm2)
  have hW_j1 : D.W j1 = Eminus a (ζf (uNode h j1 - uc) / Real.sqrt h) := by
    change (if j1 ≤ j1 then Ewell (-((j1 : ℝ) + 1 / 2)) |Yf (uNode h j1) / Real.sqrt h| / lam else _) = _
    rw [ite_eq_left le_rfl]
    unfold lam softLamVal
    have hEw : Ewell (-((j1 : ℝ) + 1 / 2)) |Yf (uNode h j1) / Real.sqrt h| ≠ 0 := (Ewell_pos _ _).ne'
    exact div_div_cancel₀ hEw
  have hW_p1 : ∀ m ∈ Finset.Icc (0 : ℤ) j1, D.W m ≤ D.W j1 := by
    intro m hm
    obtain ⟨hm0, hmj1⟩ := Finset.mem_Icc.mp hm
    change (if m ≤ j1 then _ else _) ≤ (if j1 ≤ j1 then _ else _)
    rw [ite_eq_left hmj1, ite_eq_left le_rfl]
    refine div_le_div_of_nonneg_right ?_ hlam_pos.le
    have hxm : 0 < uNode h m := by
      unfold uNode
      have hm0' : (0 : ℝ) ≤ m := by exact_mod_cast hm0
      positivity
    have hkey := ewell_soft_mono (h := h) hh hforb hcF hmatch hint hnn hxm (hu_mono hmj1) (by linarith)
    simpa only [neg_half_eq hh] using hkey
  obtain ⟨hk0, hknr⟩ := Finset.mem_Icc.mp hk
  obtain ⟨hj0, hjnr⟩ := Finset.mem_Icc.mp hj
  by_cases hkj1 : k ≤ j1
  · by_cases hjj1 : j ≤ j1
    · change (if k ≤ j1 then _ else _) ≤ (if j ≤ j1 then _ else _)
      rw [ite_eq_left hkj1, ite_eq_left hjj1]
      refine div_le_div_of_nonneg_right ?_ hlam_pos.le
      have hxk : 0 < uNode h k := by
        unfold uNode
        have hk0' : (0 : ℝ) ≤ k := by exact_mod_cast hk0
        positivity
      have hkey := ewell_soft_mono (h := h) hh hforb hcF hmatch hint hnn hxk (hu_mono hkj)
        (by linarith [hu_mono hjj1])
      simpa only [neg_half_eq hh] using hkey
    · refine (hW_p1 k (Finset.mem_Icc.mpr ⟨hk0, hkj1⟩)).trans ?_
      rw [hW_j1]
      by_cases hjj2 : j ≤ j2
      · change _ ≤ (if j ≤ j1 then _ else if j ≤ j2 then _ else _)
        rw [ite_eq_right hjj1, ite_eq_left hjj2]
        exact Eminus_mono a (hZ_mono le_rfl (by omega) hjnr) (hZ_le0 (by omega) hjj2)
      · change _ ≤ (if j ≤ j1 then _ else if j ≤ j2 then _ else _)
        rw [ite_eq_right hjj1, ite_eq_right hjj2]
        exact Eminus_le_Eswap a (hZ_le0 le_rfl hj12.le) (hZ_ge0 (by omega) hjnr)
  · have hjj1 : ¬ j ≤ j1 := by omega
    by_cases hkj2 : k ≤ j2
    · by_cases hjj2 : j ≤ j2
      · change (if k ≤ j1 then _ else if k ≤ j2 then _ else _) ≤ (if j ≤ j1 then _ else if j ≤ j2 then _ else _)
        rw [ite_eq_right hkj1, ite_eq_left hkj2, ite_eq_right hjj1, ite_eq_left hjj2]
        exact Eminus_mono a (hZ_mono (by omega) hkj hjnr) (hZ_le0 (by omega) hjj2)
      · change (if k ≤ j1 then _ else if k ≤ j2 then _ else _) ≤ (if j ≤ j1 then _ else if j ≤ j2 then _ else _)
        rw [ite_eq_right hkj1, ite_eq_left hkj2, ite_eq_right hjj1, ite_eq_right hjj2]
        exact Eminus_le_Eswap a (hZ_le0 (by omega) hkj2) (hZ_ge0 (by omega) hjnr)
    · have hjj2 : ¬ j ≤ j2 := by omega
      change (if k ≤ j1 then _ else if k ≤ j2 then _ else _) ≤ (if j ≤ j1 then _ else if j ≤ j2 then _ else _)
      rw [ite_eq_right hkj1, ite_eq_right hkj2, ite_eq_right hjj1, ite_eq_right hjj2]
      exact Eswap_mono a (hZ_ge0 (by omega) hknr) (hZ_mono (by omega) hkj hjnr)

/-! ### `PreValid` of `(softChain ...).rescale1 lam` -/

/-- **Every non-defect, non-envelope field of `PreValid` for `(softChain ...).rescale1 lam`**:
assembles `ladder` (`weber_symplecticLadder.rescale`, `pcMinus_symplecticLadder`, `pcSwap_symplecticLadder`),
`A_eq`, `Q_eq`, `A_hard`, `D_hard`, `annih`, `M_pos`, `W_pos`, `ρ_nonneg`, `ρt_pos` from `W_mono`, `env`, and
the five defect fields (`CasLb`, `Defect0`, `Defect1`, `ABd`, `BBd`). -/
theorem softChain_preValid {Par : Type*} (F : SymbolFamily Par) {uc η : ℝ} {Yf g0W ζf g0PC : ℝ → ℝ}
    {muS : ℕ → ℝ} {μ : Par} {X : ℝ} {N : ℕ} (cs : ChainConsts)
    (hη : 0 < η) (hhη : F.step N ≤ η / 4) (h52 : 5 / 2 * F.step N ≤ uc - η)
    (hucL : uc + 2 * η + F.step N < F.L)
    (hneg : ∀ x ∈ Set.Icc (-(2 * η)) (-(η / 4)), ζf x < 0)
    (hpos : ∀ x ∈ Set.Icc (η / 4) (2 * η), 0 < ζf x)
    (hWmono : ∀ k ∈ Finset.Icc (0 : ℤ) (softChain F uc η Yf g0W ζf muS g0PC μ X N).NR,
      ∀ j ∈ Finset.Icc (0 : ℤ) (softChain F uc η Yf g0W ζf muS g0PC μ X N).NR,
      k ≤ j → (softChain F uc η Yf g0W ζf muS g0PC μ X N).W k ≤
        cs.CE * (softChain F uc η Yf g0W ζf muS g0PC μ X N).W j)
    (henv : ((softChain F uc η Yf g0W ζf muS g0PC μ X N).rescale1
      (softLamVal (F.step N) (weberNR (uc - η) (F.step N)) (Yf (uNode (F.step N) (weberNR (uc - η) (F.step N))))
        (-(muEvenPoly muS 2 (F.step N) / F.step N))
        (ζf (uNode (F.step N) (weberNR (uc - η) (F.step N)) - uc)))).EnvRows cs.Kw (F.step N))
    (hcas : (softChain F uc η Yf g0W ζf muS g0PC μ X N).CasLb cs.cm (F.step N))
    (hdef0 : (softChain F uc η Yf g0W ζf muS g0PC μ X N).Defect0 cs.KD (F.step N) 1)
    (hdef1 : (softChain F uc η Yf g0W ζf muS g0PC μ X N).Defect1 cs.KD (F.step N) 1)
    (hAbd : (softChain F uc η Yf g0W ζf muS g0PC μ X N).ABd cs.KA (F.step N))
    (hBbd : (softChain F uc η Yf g0W ζf muS g0PC μ X N).BBd cs.KB (F.step N)) :
    ((softChain F uc η Yf g0W ζf muS g0PC μ X N).rescale1
      (softLamVal (F.step N) (weberNR (uc - η) (F.step N)) (Yf (uNode (F.step N) (weberNR (uc - η) (F.step N))))
        (-(muEvenPoly muS 2 (F.step N) / F.step N))
        (ζf (uNode (F.step N) (weberNR (uc - η) (F.step N)) - uc)))).PreValid cs (F.step N) 1 := by
  set h := F.step N
  have hh : 0 < h := FormalResearch.JB.stepSize_pos F.L_pos N
  set j1 := weberNR (uc - η) h
  set j2 := softJ2 ζf uc η h
  set nr := weberNR (uc + 2 * η) h
  set a := -(muEvenPoly muS 2 h / h)
  set lam := softLamVal h j1 (Yf (uNode h j1)) a (ζf (uNode h j1 - uc))
  have hlam_pos : 0 < lam := div_pos (Ewell_pos _ _) (Eminus_pos _ _)
  have hj1_ge2 : 2 ≤ j1 := two_le_weberNR hh h52
  obtain ⟨hj12, hj2nr, _, _, _, _⟩ := softJ2_spec (uc := uc) hh hη hhη hneg hpos
  have hnr_lt : nr < (N : ℤ) := weberNR_lt (L := F.L) hh (by
    dsimp only [h]; unfold SymbolFamily.step FormalResearch.JB.stepSize; field_simp)
    (by linarith) le_rfl
  refine
    { h_pos := hh
      P_pos := by simp [LadderData.rescale1, softChain]
      jj0 := by simp [LadderData.rescale1, softChain]
      jj_mono := fun p hp => by
        simp only [LadderData.rescale1, softChain] at hp ⊢
        interval_cases p
        · simp only [↓reduceIte, OfNat.zero_ne_ofNat]
          exact lt_of_lt_of_le (by norm_num) hj1_ge2
        · simp only [↓reduceIte, Nat.reduceEqDiff]
          exact hj12
        · simp only [↓reduceIte, Nat.reduceEqDiff]
          change j2 < nr - 1
          omega
      jj_last := by simp [LadderData.rescale1, softChain]
      s0_cases := Or.inl rfl
      ladder := fun p hp => by
        simp only [LadderData.rescale1, softChain, Finset.mem_Icc] at hp ⊢
        obtain ⟨hp1, hp3⟩ := hp
        interval_cases p
        · simpa [LadderData.rescaleFactor] using
            symplecticLadder_rescale
              (weber_symplecticLadder Yf (pp := weberPP F μ N) (qq := weberQQ F μ N X)) hlam_pos.ne'
        · simpa [LadderData.rescaleFactor] using
            pcMinus_symplecticLadder (γ := 1 / 2) (fun u => ζf (u - uc)) (muEvenPoly muS 2)
              (muEvenPoly_neg muS 2) (pp := pcPP F μ N) (qq := weberQQ F μ N X)
        · simpa [LadderData.rescaleFactor] using
            pcSwap_symplecticLadder (γ := 1 / 2) (fun u => ζf (u - uc)) (muEvenPoly muS 2)
              (muEvenPoly_neg muS 2) (pp := pcPP F μ N) (qq := weberQQ F μ N X)
      omega_eq := fun p hp => by
        simp only [LadderData.rescale1, softChain, Finset.mem_Icc] at hp ⊢
        obtain ⟨hp1, hp3⟩ := hp
        interval_cases p <;> simp [omegaWeb]
      A_eq := fun p hp k hk => by
        simp only [LadderData.rescale1, softChain, Finset.mem_Icc] at hp hk ⊢
        obtain ⟨hp1, hp3⟩ := hp
        have hkn : k < (N : ℤ) := lt_of_le_of_lt hk.2 hnr_lt
        interval_cases p
        · simp only [↓reduceIte, ladderA, bondUp, Dp, ddWeb]
          have e : ((k : ℝ) + 1 / 2) * h + h / 2 = ((k : ℝ) + 1) * h := by ring
          rw [e]
          exact weberPP_lattice F μ N hk.1 hkn
        · simp only [OfNat.ofNat_ne_one, ↓reduceIte, ladderA, bondUp, Dp, ddPC, mul_one]
          have e : ((k : ℝ) + 1 / 2) * h + h / 2 = ((k : ℝ) + 1) * h := by ring
          rw [e]
          exact pcPP_lattice F μ N hk.1 hkn
        · simp only [OfNat.ofNat_ne_one, ↓reduceIte, ladderA, bondUp, Dp, ddPC, mul_one]
          have e : ((k : ℝ) + 1 / 2) * h + h / 2 = ((k : ℝ) + 1) * h := by ring
          rw [e]
          exact pcPP_lattice F μ N hk.1 hkn
      Q_eq := fun p hp k hk => by
        simp only [LadderData.rescale1, softChain, ladderQ]
        exact weberQQ_lattice F μ N X k
      A_hard := fun _ => by simp [LadderData.rescale1, softChain, SymbolFamily.bondA]
      D_hard := fun _ => by
        simp only [LadderData.rescale1, softChain, Dm, ddWeb, ↓reduceIte]
        have : 1 / 2 * h - h / 2 = 0 := by ring
        rw [this, Real.sqrt_zero]
      annih := fun _ => by
        simp only [LadderData.rescale1, softChain, LadderData.rescaleFactor, ↓reduceIte]
        have h0 := weber_annih Yf hh
        rw [zero_add] at h0
        ext i
        fin_cases i
        · have hi := congrFun h0 0
          simp only [colMul, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fin.zero_eta, Fin.isValue,
            Matrix.cons_val_zero] at hi ⊢
          linear_combination lam⁻¹ * hi
        · have hi := congrFun h0 1
          simp only [colMul, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fin.mk_one, Fin.isValue,
            Matrix.cons_val_one, Matrix.cons_val_zero] at hi ⊢
          linear_combination lam⁻¹ * hi
      M_pos := fun j _ => by
        simp only [LadderData.rescale1, softChain]
        split_ifs <;> exact Real.rpow_pos_of_pos (k2_pos _ _) _
      W_pos := fun j _ => by
        simp only [LadderData.rescale1, softChain]
        split_ifs
        · exact div_pos (Ewell_pos _ _) hlam_pos
        · exact Eminus_pos _ _
        · exact Eswap_pos _ _
      W_mono := hWmono
      ρ_nonneg := fun k => (softRho_pos hh j1 k).le
      ρt_pos := fun k _ => softRho_pos hh j1 k
      cas_lb := hcas
      defect0 := hdef0
      defect1 := hdef1
      A_bd := hAbd
      B_bd := hBbd
      env := henv }

/-- **The defect inputs of the soft-edge chains (`chainW` and `softChain`)** at `m = 1`:
the five fields of `PreValid` (`cas_lb`, `defect0`, `defect1`, `A_bd`, `B_bd`) for both chains,
uniformly in `μ ∈ P`, `|X - X_s^+| ≤ δ0`, `N ≥ N1`. -/
structure SoftDefectInputs {Par : Type*} (F : SymbolFamily Par) (P : Set Par) (δ0 : ℝ)
    (chainW chain : Par → ℝ → ℕ → LadderData) (cm KD KA KB : ℝ) (N1 : ℕ) : Prop where
  cas_lbW : ∀ μ ∈ P, ∀ X, |X - F.bandHi μ| ≤ δ0 → ∀ N, N1 ≤ N → (chainW μ X N).CasLb cm (F.step N)
  defect0W : ∀ μ ∈ P, ∀ X, |X - F.bandHi μ| ≤ δ0 → ∀ N, N1 ≤ N → (chainW μ X N).Defect0 KD (F.step N) 1
  defect1W : ∀ μ ∈ P, ∀ X, |X - F.bandHi μ| ≤ δ0 → ∀ N, N1 ≤ N → (chainW μ X N).Defect1 KD (F.step N) 1
  A_bdW : ∀ μ ∈ P, ∀ X, |X - F.bandHi μ| ≤ δ0 → ∀ N, N1 ≤ N → (chainW μ X N).ABd KA (F.step N)
  B_bdW : ∀ μ ∈ P, ∀ X, |X - F.bandHi μ| ≤ δ0 → ∀ N, N1 ≤ N → (chainW μ X N).BBd KB (F.step N)
  cas_lb : ∀ μ ∈ P, ∀ X, |X - F.bandHi μ| ≤ δ0 → ∀ N, N1 ≤ N → (chain μ X N).CasLb cm (F.step N)
  defect0 : ∀ μ ∈ P, ∀ X, |X - F.bandHi μ| ≤ δ0 → ∀ N, N1 ≤ N → (chain μ X N).Defect0 KD (F.step N) 1
  defect1 : ∀ μ ∈ P, ∀ X, |X - F.bandHi μ| ≤ δ0 → ∀ N, N1 ≤ N → (chain μ X N).Defect1 KD (F.step N) 1
  A_bd : ∀ μ ∈ P, ∀ X, |X - F.bandHi μ| ≤ δ0 → ∀ N, N1 ≤ N → (chain μ X N).ABd KA (F.step N)
  B_bd : ∀ μ ∈ P, ∀ X, |X - F.bandHi μ| ≤ δ0 → ∀ N, N1 ≤ N → (chain μ X N).BBd KB (F.step N)

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.softChain_preValid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms softChain_preValid

end FormalResearch.JacobiEigenvectors.Charts
