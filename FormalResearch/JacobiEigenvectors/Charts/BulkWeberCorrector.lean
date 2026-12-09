module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.BulkWeberCorrectorUniform
public import FormalResearch.JacobiEigenvectors.Charts.BulkWeberChainCore

/-!
# Paper J, Phase III P4: the defect inputs of the bulk Weber chain

Source: `thm:eng-corr` (with the remainders `eq:eng-factor`), `prop:cha-halfrow`, `thm:cha-I`, `eq:eng-UC1`.

`bulkChain_defect_inputs` discharges `WeberDefectInputs` (`cas_lb`, `defect0`, `defect1`, `A_bd`, `B_bd`) for the bulk Weber
chain `weberChain` of the extended coordinate `bulkWeberYExt`, the leading corrector `g₀ = bulkG0` and the lattice symbols
`weberPP`, `weberQQ`, at `m = 1`, from `(E_K)` in the form `LatticeRem2` (`G_h = G_0 + O(h²)`, `B_h = B_0 + O(h²)`).

The lattice symbols differ from the model symbols `P₀`, `qq₀ = X - B₀` of the corrector theorem by `P_h - P₀ = h² RP`,
`Q_h - Q₀ = h² RQ` with bounded remainders; the defect of the model chain is `O(h²)` and `F_cas = 1 + O(h²)` uniformly
(`bulk_model_uniform`), and the remainders change each by `O(h²)` (the row `(g₀, 0)`, the propagators and `g₀` being bounded).
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Finset
open FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.TheoremA
open FormalResearch.JacobiEigenvectors.Engine

/-! ### The lattice remainder `(E_K)` at order `h²` -/

/-- `(E_K)` at order `h²` (`eq:tha-AK`): `G_h = G_0 + O(h²)`, `B_h = B_0 + O(h²)` on `[0, L]` at `h = L/(N+1)`, uniformly on `K`. -/
def LatticeRem2 {Par : Type*} (F : SymbolFamily Par) (K : Set Par) : Prop :=
  ∃ C : ℝ, ∀ μ ∈ K, ∀ N : ℕ, ∀ s ∈ Icc 0 F.L,
    |F.Gh μ (F.step N) s - F.G 0 μ s| ≤ C * F.step N ^ 2 ∧ |F.Bh μ (F.step N) s - F.B 0 μ s| ≤ C * F.step N ^ 2

/-- **`(E_K)` of any order implies `LatticeRem2`** on a compact parameter set: the higher even jets `G_{2j}, B_{2j}` (`j ≥ 1`) are
continuous on the compact `K × [0, L]` (`JetReg`), hence bounded, and `h ≤ L`, so `Σ_{j ≥ 1} h^{2j} G_{2j} = O(h²)`. -/
lemma latticeRem2_of_EK {Par : Type*} [TopologicalSpace Par] {F : SymbolFamily Par} {K : Set Par} {Kidx r : ℕ}
    (hK : IsCompact K) (h : EK F K Kidx r) : LatticeRem2 F K := by
  obtain ⟨C, hC⟩ := h.rem
  have hcont : ContinuousOn (fun p : Par × ℝ => ∑ j ∈ range (Kidx + 1),
      (|F.G (2 * j) p.1 p.2| + |F.B (2 * j) p.1 p.2|)) (K ×ˢ Icc 0 F.L) := by
    refine continuousOn_finsetSum _ fun j hj => ?_
    have hj' : j ≤ Kidx := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1 := ((h.reg j hj').1.2 0 (Nat.zero_le _))
    have h2 := ((h.reg j hj').2.2 0 (Nat.zero_le _))
    simp only [iteratedDerivWithin_zero] at h1 h2
    exact (h1.abs).add (h2.abs)
  obtain ⟨M, hM⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn hcont
  have hMb : ∀ μ ∈ K, ∀ s ∈ Icc 0 F.L, ∀ j ∈ range (Kidx + 1), |F.G (2 * j) μ s| ≤ M ∧ |F.B (2 * j) μ s| ≤ M := by
    intro μ hμ s hs j hj
    have h1 := hM (μ, s) ⟨hμ, hs⟩
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun j _ => by positivity)] at h1
    have h2 := Finset.single_le_sum (f := fun j => |F.G (2 * j) μ s| + |F.B (2 * j) μ s|)
      (fun j _ => by positivity) hj
    constructor <;> linarith [abs_nonneg (F.G (2 * j) μ s), abs_nonneg (F.B (2 * j) μ s)]
  refine ⟨C * F.L ^ (max (2 * Kidx + 1) 2 - 2) + (∑ j ∈ range Kidx, F.L ^ (2 * j)) * M, fun μ hμ N s hs => ?_⟩
  have hh : 0 < F.step N := FormalResearch.JB.stepSize_pos F.L_pos N
  have hhL : F.step N ≤ F.L := by
    unfold SymbolFamily.step FormalResearch.JB.stepSize
    rw [div_le_iff₀ (by positivity)]
    nlinarith [F.L_pos, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hLp : 0 < F.L := F.L_pos
  have hpow : ∀ n : ℕ, F.step N ^ (2 * n + 2) ≤ F.L ^ (2 * n) * F.step N ^ 2 := fun n => by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh.le hhL _) (by positivity)
  have hpow_rem : F.step N ^ max (2 * Kidx + 1) 2 ≤ F.L ^ (max (2 * Kidx + 1) 2 - 2) * F.step N ^ 2 := by
    have e : F.step N ^ max (2 * Kidx + 1) 2 = F.step N ^ (max (2 * Kidx + 1) 2 - 2) * F.step N ^ 2 := by
      rw [← pow_add]; congr 1; omega
    rw [e]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh.le hhL _) (by positivity)
  have key : ∀ (f : ℕ → Par → ℝ → ℝ) (Fh : ℝ),
      (∀ j ∈ range (Kidx + 1), |f (2 * j) μ s| ≤ M) →
      |Fh - ∑ j ∈ range (Kidx + 1), F.step N ^ (2 * j) * f (2 * j) μ s| ≤ C * F.step N ^ max (2 * Kidx + 1) 2 →
      |Fh - f 0 μ s| ≤ (C * F.L ^ (max (2 * Kidx + 1) 2 - 2) + (∑ j ∈ range Kidx, F.L ^ (2 * j)) * M) * F.step N ^ 2 := by
    intro f Fh hf hrem
    have e : Fh - f 0 μ s = (Fh - ∑ j ∈ range (Kidx + 1), F.step N ^ (2 * j) * f (2 * j) μ s) +
        ∑ j ∈ range Kidx, F.step N ^ (2 * j + 2) * f (2 * (j + 1)) μ s := by
      rw [Finset.sum_range_succ' (fun j => F.step N ^ (2 * j) * f (2 * j) μ s)]
      simp only [Nat.mul_zero, pow_zero, one_mul]
      rw [show ∑ j ∈ range Kidx, F.step N ^ (2 * (j + 1)) * f (2 * (j + 1)) μ s =
        ∑ j ∈ range Kidx, F.step N ^ (2 * j + 2) * f (2 * (j + 1)) μ s from
        Finset.sum_congr rfl fun j _ => by rw [show 2 * (j + 1) = 2 * j + 2 by ring]]
      ring
    have hsum : |∑ j ∈ range Kidx, F.step N ^ (2 * j + 2) * f (2 * (j + 1)) μ s| ≤
        (∑ j ∈ range Kidx, F.L ^ (2 * j)) * M * F.step N ^ 2 := by
      calc _ ≤ ∑ j ∈ range Kidx, |F.step N ^ (2 * j + 2) * f (2 * (j + 1)) μ s| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ range Kidx, F.L ^ (2 * j) * F.step N ^ 2 * M := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [abs_mul, abs_of_pos (by positivity)]
            exact mul_le_mul (hpow j) (hf (j + 1) (by
              have := Finset.mem_range.mp hj; exact Finset.mem_range.mpr (by omega))) (abs_nonneg _) (by positivity)
        _ = _ := by rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
    have hmain : C * F.step N ^ max (2 * Kidx + 1) 2 ≤ C * F.L ^ (max (2 * Kidx + 1) 2 - 2) * F.step N ^ 2 := by
      have hC0 : 0 ≤ C := by
        have := (abs_nonneg _).trans hrem
        by_contra hneg
        replace hneg := not_le.mp hneg
        have hp : 0 < F.step N ^ max (2 * Kidx + 1) 2 := by positivity
        nlinarith
      nlinarith
    rw [e]
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ C * F.step N ^ max (2 * Kidx + 1) 2 + (∑ j ∈ range Kidx, F.L ^ (2 * j)) * M * F.step N ^ 2 := add_le_add hrem hsum
      _ ≤ _ := by nlinarith
  exact ⟨key F.G _ (fun j hj => (hMb μ hμ s hs j hj).1) (hC μ hμ N s hs).1,
    key F.B _ (fun j hj => (hMb μ hμ s hs j hj).2) (hC μ hμ N s hs).2⟩

/-! ### Algebra of the rows -/

lemma defectRow_g_formula (pp qq : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (PiP PiM : ℝ → ℝ → M2) (u h : ℝ) (k : Fin 2) :
    defectRow pp qq (fun u _ => g u) (fun _ _ => 0) PiP PiM u h k =
      pp (u + h / 2) h * (g (u + h) * PiP u h 0 k) + pp (u - h / 2) h * (g (u - h) * PiM u h 0 k) -
        qq u h * (g u * (if k = 0 then 1 else 0)) := by
  fin_cases k <;> simp [defectRow, vrow, rowMul]

lemma Fcas_g_formula (pp : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (PiM : ℝ → ℝ → M2) (s h : ℝ) :
    Fcas pp (fun u _ => g u) (fun _ _ => 0) PiM s h =
      pp s h * (g (s + h / 2) * (g (s - h / 2) * PiM (s + h / 2) h 0 1)) := by
  simp [Fcas, rowDet, vrow, rowMul]

/-- The square root is Lipschitz away from `0`: `|√a - √b| ≤ |a - b| / √b`. -/
lemma abs_sqrt_sub_sqrt_le {a b : ℝ} (hb : 0 < b) :
    |Real.sqrt a - Real.sqrt b| ≤ |a - b| / Real.sqrt b := by
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  rw [le_div_iff₀ hsb]
  rcases lt_or_ge a 0 with ha | ha
  · rw [Real.sqrt_eq_zero_of_nonpos ha.le, zero_sub, abs_neg, abs_of_pos hsb]
    have h1 : b ≤ |a - b| := by rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
    nlinarith [Real.sq_sqrt hb.le]
  · have hsa := Real.sqrt_nonneg a
    have e : (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) = a - b := by
      nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb.le]
    have hsum : 0 ≤ Real.sqrt a + Real.sqrt b := by positivity
    have h2 : |Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b) = |a - b| := by
      calc |Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b)
          = |(Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b)| := by rw [abs_mul, abs_of_nonneg hsum]
        _ = |a - b| := by rw [e]
    nlinarith [mul_nonneg (abs_nonneg (Real.sqrt a - Real.sqrt b)) hsa]

/-! ### The lattice symbols are `O(h²)` close to the model symbols -/

section Close

variable {Par : Type*} (F : SymbolFamily Par) {K : Set Par}

/-- `P₀ ≥ pmin = √((L - T) g_*)` on `[0, T]`, `T < L`. -/
lemma bulkP0Ext_lower {gs T : ℝ} (hG : ∀ μ ∈ K, ∀ s ∈ Icc 0 F.L, gs ≤ F.G 0 μ s) (hgs : 0 < gs) (hT : T < F.L)
    {μ : Par} (hμ : μ ∈ K) {s : ℝ} (hs : s ∈ Icc 0 T) :
    Real.sqrt ((F.L - T) * gs) ≤ bulkP0Ext F μ s := by
  rw [bulkP0Ext_eq F μ hs.1]
  refine Real.sqrt_le_sqrt ?_
  have h1 : gs ≤ F.G 0 μ s := hG μ hμ s ⟨hs.1, hs.2.trans hT.le⟩
  have h2 : F.L - T ≤ F.L - s := by linarith [hs.2]
  exact mul_le_mul h2 h1 hgs.le (by linarith [hs.2])

/-- **The lattice `P_h` is `O(h²)` close to `P₀`** (`(E_K)`, the Lipschitz bound of `√`). -/
lemma weberPP_close {gs T CE : ℝ} (hG : ∀ μ ∈ K, ∀ s ∈ Icc 0 F.L, gs ≤ F.G 0 μ s) (hgs : 0 < gs) (hT : T < F.L)
    (hCE : ∀ μ ∈ K, ∀ N : ℕ, ∀ s ∈ Icc 0 F.L, |F.Gh μ (F.step N) s - F.G 0 μ s| ≤ CE * F.step N ^ 2)
    {μ : Par} (hμ : μ ∈ K) (N : ℕ) {s : ℝ} (hs : s ∈ Icc 0 T) :
    |weberPP F μ N s (F.step N) - bulkP0Ext F μ s| ≤
      (F.L * |CE| / Real.sqrt ((F.L - T) * gs)) * F.step N ^ 2 := by
  have hsL : s ∈ Icc 0 F.L := ⟨hs.1, hs.2.trans hT.le⟩
  have hpmin : 0 < Real.sqrt ((F.L - T) * gs) := Real.sqrt_pos.mpr (mul_pos (by linarith) hgs)
  have hlow := bulkP0Ext_lower F hG hgs hT hμ hs
  have hb : 0 < (F.L - s) * F.G 0 μ s :=
    mul_pos (by linarith [hs.2]) (lt_of_lt_of_le hgs (hG μ hμ s hsL))
  rw [bulkP0Ext_eq F μ hs.1]
  have hpp : weberPP F μ N s (F.step N) = Real.sqrt ((F.L - s) * F.Gh μ (F.step N) s) := by
    simp [weberPP, hs.1]
  rw [hpp]
  have hsq := abs_sqrt_sub_sqrt_le (a := (F.L - s) * F.Gh μ (F.step N) s) hb
  have hlow' : Real.sqrt ((F.L - T) * gs) ≤ Real.sqrt ((F.L - s) * F.G 0 μ s) := by
    rwa [bulkP0Ext_eq F μ hs.1] at hlow
  have hnum : |(F.L - s) * F.Gh μ (F.step N) s - (F.L - s) * F.G 0 μ s| ≤ F.L * |CE| * F.step N ^ 2 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by linarith [hs.2] : 0 ≤ F.L - s)]
    have h1 := hCE μ hμ N s hsL
    have h2 : CE * F.step N ^ 2 ≤ |CE| * F.step N ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self CE) (sq_nonneg _)
    have h3 : F.L - s ≤ F.L := by linarith [hs.1]
    calc (F.L - s) * |F.Gh μ (F.step N) s - F.G 0 μ s| ≤ F.L * (|CE| * F.step N ^ 2) :=
          mul_le_mul h3 (h1.trans h2) (abs_nonneg _) F.L_pos.le
      _ = F.L * |CE| * F.step N ^ 2 := by ring
  calc _ ≤ |(F.L - s) * F.Gh μ (F.step N) s - (F.L - s) * F.G 0 μ s| / Real.sqrt ((F.L - s) * F.G 0 μ s) := hsq
    _ ≤ (F.L * |CE| * F.step N ^ 2) / Real.sqrt ((F.L - T) * gs) := by
        calc _ ≤ |(F.L - s) * F.Gh μ (F.step N) s - (F.L - s) * F.G 0 μ s| / Real.sqrt ((F.L - T) * gs) :=
              div_le_div_of_nonneg_left (abs_nonneg _) hpmin hlow'
          _ ≤ _ := div_le_div_of_nonneg_right hnum hpmin.le
    _ = _ := by ring

/-- **The lattice `Q_h = X - B_h` is `O(h²)` close to `Q₀ = X - B₀`**. -/
lemma weberQQ_close {CE : ℝ}
    (hCE : ∀ μ ∈ K, ∀ N : ℕ, ∀ s ∈ Icc 0 F.L, |F.Bh μ (F.step N) s - F.B 0 μ s| ≤ CE * F.step N ^ 2)
    {μ : Par} (hμ : μ ∈ K) (N : ℕ) (X : ℝ) {u : ℝ} (hu : u ∈ Icc 0 F.L) :
    |weberQQ F μ N X u (F.step N) - (X - F.B 0 μ u)| ≤ |CE| * F.step N ^ 2 := by
  have e : weberQQ F μ N X u (F.step N) - (X - F.B 0 μ u) = -(F.Bh μ (F.step N) u - F.B 0 μ u) := by
    simp [weberQQ]
  rw [e, abs_neg]
  exact (hCE μ hμ N u hu).trans (mul_le_mul_of_nonneg_right (le_abs_self CE) (sq_nonneg _))

end Close

/-! ### Unfolding the five defect fields on `weberChain` -/

section Unfold

variable {Par : Type*} (F : SymbolFamily Par) (c : ℝ) (Yf g0 : ℝ → ℝ) (pp qq : ℝ → ℝ → ℝ) (μ : Par) (X : ℝ) (N : ℕ)

lemma weberChain_casLb_of {cm : ℝ}
    (h : ∀ k ∈ Finset.Icc (0 : ℤ) (weberNR c (F.step N)), cm ≤
      |Fcas pp (fun u _ => g0 u) (fun _ _ => 0) (weberPiM Yf)
        (((k : ℝ) + 1 / 2) * F.step N + F.step N / 2) (F.step N)|) :
    (weberChain F c Yf g0 pp qq μ X N).CasLb cm (F.step N) := by
  intro p hp k hk
  have hp1 : p = 1 := by
    have := Finset.mem_Icc.mp hp
    have hP : (weberChain F c Yf g0 pp qq μ X N).P = 1 := rfl
    omega
  subst hp1
  rw [weberChain_window] at hk
  exact h k hk

lemma weberChain_defect0_of {KD : ℝ}
    (h : ∀ k ∈ Finset.Icc (0 : ℤ) (weberNR c (F.step N) - 1),
      |defectRow pp qq (fun u _ => g0 u) (fun _ _ => 0) (weberPiP Yf) (weberPiM Yf)
        (((k : ℝ) + 1 / 2) * F.step N) (F.step N) 0| ≤ KD * F.step N ^ 2) :
    (weberChain F c Yf g0 pp qq μ X N).Defect0 KD (F.step N) 1 := by
  intro p hp k hk
  have hp1 : p = 1 := by
    have := Finset.mem_Icc.mp hp
    have hP : (weberChain F c Yf g0 pp qq μ X N).P = 1 := rfl
    omega
  subst hp1
  have hk' : k ∈ Finset.Icc (0 : ℤ) (weberNR c (F.step N) - 1) := by simpa [weberChain, eqLo] using hk
  have := h k hk'
  simpa [weberChain] using this

lemma weberChain_defect1_of {KD : ℝ}
    (h : ∀ k ∈ Finset.Icc (0 : ℤ) (weberNR c (F.step N) - 1),
      |defectRow pp qq (fun u _ => g0 u) (fun _ _ => 0) (weberPiP Yf) (weberPiM Yf)
        (((k : ℝ) + 1 / 2) * F.step N) (F.step N) 1| ≤ KD * F.step N ^ 2) :
    (weberChain F c Yf g0 pp qq μ X N).Defect1 KD (F.step N) 1 := by
  intro p hp k hk
  have hp1 : p = 1 := by
    have := Finset.mem_Icc.mp hp
    have hP : (weberChain F c Yf g0 pp qq μ X N).P = 1 := rfl
    omega
  subst hp1
  have hk' : k ∈ Finset.Icc (0 : ℤ) (weberNR c (F.step N) - 1) := by simpa [weberChain, eqLo] using hk
  have := h k hk'
  simpa [weberChain] using this

lemma weberChain_aBd_of {KA : ℝ}
    (h : ∀ k ∈ Finset.Icc (0 : ℤ) (weberNR c (F.step N)), |g0 (((k : ℝ) + 1 / 2) * F.step N)| ≤ KA) :
    (weberChain F c Yf g0 pp qq μ X N).ABd KA (F.step N) := by
  intro p hp k hk
  have hp1 : p = 1 := by
    have := Finset.mem_Icc.mp hp
    have hP : (weberChain F c Yf g0 pp qq μ X N).P = 1 := rfl
    omega
  subst hp1
  rw [weberChain_window] at hk
  exact h k hk

lemma weberChain_bBd (KB : ℝ) (hKB : 0 ≤ KB) :
    (weberChain F c Yf g0 pp qq μ X N).BBd KB (F.step N) := by
  intro p hp k hk
  simpa [weberChain] using hKB

end Unfold

/-! ### Two elementary comparison lemmas -/

/-- Perturbing the symbols in the row `P₁ (g₁ A₁) + P₂ (g₂ A₂) - Q (g₀ e)` by `e₁, e₂, e_q` changes it by at most
`e₁ B_g B_p + e₂ B_g B_p + e_q B_g`. -/
lemma chain_row_bound {P1 P2 Q p1 p2 q g1 g2 g0 A1 A2 e e1 e2 eq Bg Bp : ℝ} (hBg : 0 ≤ Bg)
    (h1 : |P1 - p1| ≤ e1) (h2 : |P2 - p2| ≤ e2) (h3 : |Q - q| ≤ eq) (hg1 : |g1| ≤ Bg) (hg2 : |g2| ≤ Bg)
    (hg0 : |g0| ≤ Bg) (hA1 : |A1| ≤ Bp) (hA2 : |A2| ≤ Bp) (he : |e| ≤ 1) :
    |(P1 * (g1 * A1) + P2 * (g2 * A2) - Q * (g0 * e)) - (p1 * (g1 * A1) + p2 * (g2 * A2) - q * (g0 * e))| ≤
      e1 * Bg * Bp + e2 * Bg * Bp + eq * Bg := by
  have e0 : (P1 * (g1 * A1) + P2 * (g2 * A2) - Q * (g0 * e)) - (p1 * (g1 * A1) + p2 * (g2 * A2) - q * (g0 * e)) =
      (P1 - p1) * (g1 * A1) + (P2 - p2) * (g2 * A2) - (Q - q) * (g0 * e) := by ring
  rw [e0]
  have t1 : |(P1 - p1) * (g1 * A1)| ≤ e1 * Bg * Bp := by
    rw [abs_mul, abs_mul, ← mul_assoc]
    exact mul_le_mul (mul_le_mul h1 hg1 (abs_nonneg _) ((abs_nonneg _).trans h1))
      hA1 (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans h1) hBg)
  have t2 : |(P2 - p2) * (g2 * A2)| ≤ e2 * Bg * Bp := by
    rw [abs_mul, abs_mul, ← mul_assoc]
    exact mul_le_mul (mul_le_mul h2 hg2 (abs_nonneg _) ((abs_nonneg _).trans h2))
      hA2 (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans h2) hBg)
  have t3 : |(Q - q) * (g0 * e)| ≤ eq * Bg := by
    rw [abs_mul, abs_mul]
    calc |Q - q| * (|g0| * |e|) ≤ eq * (Bg * 1) :=
          mul_le_mul h3 (mul_le_mul hg0 he (abs_nonneg _) hBg) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            ((abs_nonneg _).trans h3)
      _ = eq * Bg := by ring
  calc _ ≤ |(P1 - p1) * (g1 * A1) + (P2 - p2) * (g2 * A2)| + |(Q - q) * (g0 * e)| := abs_sub _ _
    _ ≤ (|(P1 - p1) * (g1 * A1)| + |(P2 - p2) * (g2 * A2)|) + |(Q - q) * (g0 * e)| := by
        gcongr; exact abs_add_le _ _
    _ ≤ _ := by linarith

/-- The Casoratian lower bound: `F_cas = P G`, the model `p G` has `|p G - 1| ≤ C₂ h²`, `p ≥ p_min`, `|P - p| ≤ C_P h²`. -/
lemma cas_lb_pure {chain model P p G pmin CP C2 h2 : ℝ} (hpm : 0 < pmin) (hp : pmin ≤ p)
    (hmodel : model = p * G) (hchain : chain = P * G) (hdiff : |P - p| ≤ CP * h2)
    (hm1 : |model - 1| ≤ C2 * h2) (hh2 : 0 ≤ h2) (hCP : 0 ≤ CP) 
    (hsmall : (C2 + 2 * CP / pmin) * h2 ≤ 1 / 2) : 1 / 2 ≤ |chain| := by
  have hC2h : C2 * h2 ≤ 1 / 2 := by
    have : 0 ≤ 2 * CP / pmin * h2 := by positivity
    nlinarith
  have hmod : |model| ≤ 3 / 2 := by
    have := abs_sub_abs_le_abs_sub model 1
    rw [abs_one] at this
    linarith
  have hG : |G| ≤ 3 / 2 / pmin := by
    rw [le_div_iff₀ hpm]
    have : |model| = p * |G| := by rw [hmodel, abs_mul, abs_of_pos (hpm.trans_le hp)]
    nlinarith [abs_nonneg G]
  have hdm : |chain - model| ≤ CP * h2 * (3 / 2 / pmin) := by
    have : chain - model = (P - p) * G := by rw [hchain, hmodel]; ring
    rw [this, abs_mul]
    exact mul_le_mul hdiff hG (abs_nonneg _) (mul_nonneg hCP hh2)
  have h1 : |chain - 1| ≤ 1 / 2 := by
    calc |chain - 1| ≤ |chain - model| + |model - 1| := by
          have := abs_add_le (chain - model) (model - 1)
          rwa [sub_add_sub_cancel] at this
      _ ≤ CP * h2 * (3 / 2 / pmin) + C2 * h2 := add_le_add hdm hm1
      _ ≤ (C2 + 2 * CP / pmin) * h2 := by
          have : CP * h2 * (3 / 2 / pmin) ≤ 2 * CP / pmin * h2 := by
            rw [show CP * h2 * (3 / 2 / pmin) = (3 / 4) * (2 * CP / pmin * h2) by field_simp; ring]
            have : 0 ≤ 2 * CP / pmin * h2 := by positivity
            nlinarith
          nlinarith
      _ ≤ 1 / 2 := hsmall
  have := abs_sub_abs_le_abs_sub 1 chain
  rw [abs_one, abs_sub_comm] at this
  linarith

/-! ### The defect inputs -/

lemma abs_le_of_close {a b d m : ℝ} (h : |a - b| ≤ d) (hb : |b| ≤ m) : |a| ≤ d + m := by
  linarith [abs_sub_abs_le_abs_sub a b]

lemma nr_mul_le {c h : ℝ} (hh : 0 < h) : ((weberNR c h : ℤ) : ℝ) * h + h / 2 ≤ c := by
  have := (weberNR_spec c h).1
  rw [le_div_iff₀ hh] at this
  nlinarith

/-- **The defect inputs of the bulk Weber chain** (`thm:eng-corr`, `prop:cha-halfrow`, `eq:eng-UC1`; package P4): for the extended
coordinate `bulkWeberYExt`, the leading corrector `bulkG0` and the lattice symbols `weberPP`, `weberQQ`, the five fields of
`WeberDefectInputs` hold at `m = 1`, uniformly in `μ ∈ K`, `X ∈ [Jlo, Jhi]`, `N ≥ N1`, from `(E_K)` in the form `LatticeRem2`. -/
theorem bulkChain_defect_inputs {Par : Type*} [TopologicalSpace Par] {F : SymbolFamily Par} {K : Set Par}
    {Jlo Jhi c' c σ : ℝ}
    (hK : IsCompact K) (hhyp : HypOn F K) (hreg : PrincipalReg F K 5)
    (hband : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.bandLo μ < X ∧ X < F.bandHi μ)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L)
    (hoverlap : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X + σ ≤ c' ∧ c + σ < F.uPlus μ X)
    (hE : LatticeRem2 F K) :
    ∃ (cm KD KA KB : ℝ) (N1 : ℕ), 0 < cm ∧ 0 ≤ KD ∧ 0 ≤ KA ∧ 0 ≤ KB ∧
      WeberDefectInputs K Jlo Jhi F.step
        (fun μ X N => weberChain F c (bulkWeberYExt F μ X) (bulkG0 F μ X) (weberPP F μ N) (weberQQ F μ N X) μ X N)
        cm KD KA KB 1 N1 := by
  classical
  by_cases hKe : K = ∅
  · subst hKe
    exact ⟨1, 0, 0, 0, 0, one_pos, le_rfl, le_rfl, le_rfl,
      ⟨fun μ hμ => (Set.notMem_empty _ hμ).elim, fun μ hμ => (Set.notMem_empty _ hμ).elim,
        fun μ hμ => (Set.notMem_empty _ hμ).elim, fun μ hμ => (Set.notMem_empty _ hμ).elim,
        fun μ hμ => (Set.notMem_empty _ hμ).elim⟩⟩
  obtain ⟨μ0, hμ0⟩ := Set.nonempty_iff_ne_empty.mpr hKe
  obtain ⟨gs, hgs⟩ := id hhyp
  have hgspos : 0 < gs := (hgs μ0 hμ0).gstar_pos
  have hGlb : ∀ μ ∈ K, ∀ s ∈ Icc 0 F.L, gs ≤ F.G 0 μ s := fun μ hμ s hs => (hgs μ hμ).G0_lb s hs
  obtain ⟨η, Bg, Bp, cg, C1, C2, δ, hη, hη4, hδ, hcg, hg, hPi, hrow, hcas⟩ :=
    bulk_model_uniform hK hhyp hreg hband hgeom hoverlap
  obtain ⟨CE, hCE⟩ := hE
  have hCEG : ∀ μ ∈ K, ∀ N : ℕ, ∀ s ∈ Icc 0 F.L, |F.Gh μ (F.step N) s - F.G 0 μ s| ≤ CE * F.step N ^ 2 :=
    fun μ hμ N s hs => (hCE μ hμ N s hs).1
  have hCEB : ∀ μ ∈ K, ∀ N : ℕ, ∀ s ∈ Icc 0 F.L, |F.Bh μ (F.step N) s - F.B 0 μ s| ≤ CE * F.step N ^ 2 :=
    fun μ hμ N s hs => (hCE μ hμ N s hs).2
  have hσ : 0 < σ := hgeom.2.2.1
  have hc : 0 < c := by linarith [hgeom.1, hgeom.2.1]
  have hT : c + σ / 2 < F.L := by linarith [hgeom.2.2.2]
  have hLpos := F.L_pos
  obtain ⟨pmin, hpmin_def⟩ : ∃ pmin, pmin = Real.sqrt ((F.L - (c + σ / 2)) * gs) := ⟨_, rfl⟩
  have hpmin : 0 < pmin := by
    rw [hpmin_def]; exact Real.sqrt_pos.mpr (mul_pos (by linarith) hgspos)
  obtain ⟨CP, hCP_def⟩ : ∃ CP, CP = F.L * |CE| / pmin := ⟨_, rfl⟩
  have hCP : 0 ≤ CP := by rw [hCP_def]; positivity
  obtain ⟨M, hM_def⟩ : ∃ M, M = |C2| + 2 * CP / pmin := ⟨_, rfl⟩
  have hM : 0 ≤ M := by rw [hM_def]; positivity
  obtain ⟨KD, hKD_def⟩ : ∃ KD, KD = |C1| + 2 * CP * |Bg| * |Bp| + |CE| * |Bg| := ⟨_, rfl⟩
  have hKD : 0 ≤ KD := by rw [hKD_def]; positivity
  have ht : 0 < min (min (η / 2) (δ / 2)) (min σ (min 1 (1 / (2 * (M + 1))))) := by
    refine lt_min (lt_min (by linarith) (by linarith)) (lt_min hσ (lt_min one_pos (by positivity)))
  obtain ⟨N3, hN3⟩ := exists_step_le F ht
  -- the facts shared by all fields
  have hsteps : ∀ N, N3 ≤ N → 0 < F.step N ∧ F.step N ≤ η / 2 ∧ F.step N ≤ δ / 2 ∧ F.step N ≤ σ ∧ F.step N ≤ 1 ∧
      F.step N * (2 * (M + 1)) ≤ 1 := by
    intro N hN
    have h0 : 0 < F.step N := FormalResearch.JB.stepSize_pos F.L_pos N
    have hst := hN3 N hN
    have hA := hst.trans (min_le_left _ _)
    have hB := hst.trans (min_le_right _ _)
    refine ⟨h0, hA.trans (min_le_left _ _), hA.trans (min_le_right _ _), hB.trans (min_le_left _ _),
      (hB.trans (min_le_right _ _)).trans (min_le_left _ _), ?_⟩
    have := (hB.trans (min_le_right _ _)).trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  have hgabs : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, ∀ u ∈ Icc (-(2 * η)) (c + 2 * η), |bulkG0 F μ X u| ≤ |Bg| := by
    intro μ hμ X hX u hu
    have := hg μ hμ X hX u hu
    rw [abs_of_pos (hcg.trans_le this.1)]
    exact this.2.trans (le_abs_self _)
  have hrowL : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, ∀ N, N3 ≤ N → ∀ k ∈ Finset.Icc (0 : ℤ) (weberNR c (F.step N) - 1),
      ∀ i : Fin 2, |defectRow (weberPP F μ N) (weberQQ F μ N X) (fun u _ => bulkG0 F μ X u) (fun _ _ => 0)
        (weberPiP (bulkWeberYExt F μ X)) (weberPiM (bulkWeberYExt F μ X))
        (((k : ℝ) + 1 / 2) * F.step N) (F.step N) i| ≤ KD * F.step N ^ 2 := by
    intro μ hμ X hX N hN k hk i
    obtain ⟨hh, hη2, hδ2, hσ', -, -⟩ := hsteps N hN
    have hnr := nr_mul_le (c := c) hh
    set h := F.step N with hhdef
    have hk0 : 0 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk1 : k + 1 ≤ weberNR c h := by have := (Finset.mem_Icc.mp hk).2; omega
    have hk0r : (0 : ℝ) ≤ k := by exact_mod_cast hk0
    have hk1r : (k : ℝ) + 1 ≤ ((weberNR c h : ℤ) : ℝ) := by exact_mod_cast hk1
    have hkh := mul_le_mul_of_nonneg_right hk1r hh.le
    have hkh0 : 0 ≤ (k : ℝ) * h := mul_nonneg hk0r hh.le
    have hu0 : 0 ≤ ((k : ℝ) + 1 / 2) * h := by positivity
    have huc : ((k : ℝ) + 1 / 2) * h + h ≤ c := by linarith
    have hη2' : 4 * η ≤ σ := hη4
    have hJ : ∀ x, -(h / 2) ≤ x → x ≤ c + h → x ∈ Icc (-(2 * η)) (c + 2 * η) := fun x h1 h2 =>
      ⟨by linarith, by linarith⟩
    have hP1 : ((k : ℝ) + 1 / 2) * h + h / 2 ∈ Icc 0 (c + σ / 2) := ⟨by positivity, by linarith⟩
    have hP2 : ((k : ℝ) + 1 / 2) * h - h / 2 ∈ Icc 0 (c + σ / 2) :=
      ⟨by linarith, by linarith⟩
    have hq : bulkQQ0 F μ X (((k : ℝ) + 1 / 2) * h) = X - F.B 0 μ (((k : ℝ) + 1 / 2) * h) :=
      bulkQQ0_eq hK hhyp hreg hband hgeom hoverlap hμ hX ⟨hu0, by linarith⟩
    have hm := hrow μ hμ X hX (((k : ℝ) + 1 / 2) * h) ⟨hu0, by linarith⟩ h (by rw [abs_of_pos hh]; linarith) i
    rw [defectRow_g_formula] at hm
    rw [defectRow_g_formula]
    rw [hq] at hm
    have hLP : ∀ s ∈ Icc 0 (c + σ / 2), |weberPP F μ N s h - bulkP0Ext F μ s| ≤ CP * h ^ 2 := by
      intro s hs
      have := weberPP_close F hGlb hgspos hT hCEG hμ N hs
      rwa [← hpmin_def, ← hCP_def] at this
    have hLQ : |weberQQ F μ N X (((k : ℝ) + 1 / 2) * h) h - (X - F.B 0 μ (((k : ℝ) + 1 / 2) * h))| ≤ |CE| * h ^ 2 :=
      weberQQ_close F hCEB hμ N X ⟨hu0, by linarith [hT, huc, hh, hσ']⟩
    have hPiB := hPi μ hμ X hX (((k : ℝ) + 1 / 2) * h) ⟨hu0, by linarith⟩ h (by rw [abs_of_pos hh]; linarith) 0 i
    have hg1 : |bulkG0 F μ X (((k : ℝ) + 1 / 2) * h + h)| ≤ |Bg| :=
      hgabs μ hμ X hX _ (hJ _ (by linarith) (by linarith))
    have hg2 : |bulkG0 F μ X (((k : ℝ) + 1 / 2) * h - h)| ≤ |Bg| :=
      hgabs μ hμ X hX _ (hJ _ (by linarith) (by linarith))
    have hg3 : |bulkG0 F μ X (((k : ℝ) + 1 / 2) * h)| ≤ |Bg| :=
      hgabs μ hμ X hX _ (hJ _ (by linarith) (by linarith))
    have he : |(if i = 0 then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
    have hd := chain_row_bound (abs_nonneg Bg) (hLP _ hP1) (hLP _ hP2) hLQ hg1 hg2 hg3
      (hPiB.1.trans (le_abs_self _)) (hPiB.2.trans (le_abs_self _)) he
    rw [abs_of_pos hh] at hm
    have h1 : C1 * h ^ 2 ≤ |C1| * h ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
    have h3 := abs_le_of_close hd hm
    rw [hKD_def]
    linarith
  have hcasL : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, ∀ N, N3 ≤ N → ∀ k ∈ Finset.Icc (0 : ℤ) (weberNR c (F.step N)),
      1 / 2 ≤ |Fcas (weberPP F μ N) (fun u _ => bulkG0 F μ X u) (fun _ _ => 0) (weberPiM (bulkWeberYExt F μ X))
        (((k : ℝ) + 1 / 2) * F.step N + F.step N / 2) (F.step N)| := by
    intro μ hμ X hX N hN k hk
    obtain ⟨hh, hη2, hδ2, hσ', h1, h2⟩ := hsteps N hN
    have hnr := nr_mul_le (c := c) hh
    set h := F.step N with hhdef
    have hk0 : 0 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk1 : k ≤ weberNR c h := (Finset.mem_Icc.mp hk).2
    have hk0r : (0 : ℝ) ≤ k := by exact_mod_cast hk0
    have hk1r : (k : ℝ) ≤ ((weberNR c h : ℤ) : ℝ) := by exact_mod_cast hk1
    have hkh := mul_le_mul_of_nonneg_right hk1r hh.le
    have hkh0 : 0 ≤ (k : ℝ) * h := mul_nonneg hk0r hh.le
    have hs0 : 0 ≤ ((k : ℝ) + 1 / 2) * h + h / 2 := by linarith
    have hsc : ((k : ℝ) + 1 / 2) * h + h / 2 ≤ c + h / 2 := by linarith
    have hmodel := hcas μ hμ X hX (((k : ℝ) + 1 / 2) * h + h / 2)
      ⟨by linarith, by linarith⟩ h (by rw [abs_of_pos hh]; linarith)
    rw [abs_of_pos hh] at hmodel
    have hLP : |weberPP F μ N (((k : ℝ) + 1 / 2) * h + h / 2) h - bulkP0Ext F μ (((k : ℝ) + 1 / 2) * h + h / 2)| ≤
        CP * h ^ 2 := by
      have := weberPP_close F hGlb hgspos hT hCEG hμ N (s := ((k : ℝ) + 1 / 2) * h + h / 2) ⟨hs0, by linarith⟩
      rwa [← hpmin_def, ← hCP_def] at this
    have hlow : pmin ≤ bulkP0Ext F μ (((k : ℝ) + 1 / 2) * h + h / 2) := by
      rw [hpmin_def]
      exact bulkP0Ext_lower F hGlb hgspos hT hμ ⟨hs0, by linarith⟩
    refine cas_lb_pure (pmin := pmin) (CP := CP) (C2 := |C2|) (h2 := h ^ 2) hpmin hlow
      (Fcas_g_formula (fun s _ => bulkP0Ext F μ s) (bulkG0 F μ X) (weberPiM (bulkWeberYExt F μ X)) _ h)
      (Fcas_g_formula (weberPP F μ N) (bulkG0 F μ X) (weberPiM (bulkWeberYExt F μ X)) _ h) hLP
      (hmodel.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))) (sq_nonneg _) hCP ?_
    rw [← hM_def]
    have hh2 : h ^ 2 ≤ h := by nlinarith
    have := mul_le_mul_of_nonneg_left hh2 hM
    nlinarith
  have hAL : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, ∀ N, N3 ≤ N → ∀ k ∈ Finset.Icc (0 : ℤ) (weberNR c (F.step N)),
      |bulkG0 F μ X (((k : ℝ) + 1 / 2) * F.step N)| ≤ |Bg| := by
    intro μ hμ X hX N hN k hk
    obtain ⟨hh, hη2, hδ2, hσ', h1, h2⟩ := hsteps N hN
    have hnr := nr_mul_le (c := c) hh
    set h := F.step N with hhdef
    have hk0 : 0 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk1 : k ≤ weberNR c h := (Finset.mem_Icc.mp hk).2
    have hk0r : (0 : ℝ) ≤ k := by exact_mod_cast hk0
    have hk1r : (k : ℝ) ≤ ((weberNR c h : ℤ) : ℝ) := by exact_mod_cast hk1
    have hkh := mul_le_mul_of_nonneg_right hk1r hh.le
    have hkh0 : 0 ≤ (k : ℝ) * h := mul_nonneg hk0r hh.le
    exact hgabs μ hμ X hX _ ⟨by linarith, by linarith⟩
  refine ⟨1 / 2, KD, |Bg|, 0, N3, by norm_num, hKD, abs_nonneg _, le_rfl, ?_⟩
  refine ⟨fun μ hμ X hX N hN => ?_, fun μ hμ X hX N hN => ?_, fun μ hμ X hX N hN => ?_,
    fun μ hμ X hX N hN => ?_, fun μ hμ X hX N hN => ?_⟩
  · exact weberChain_casLb_of F c _ _ _ _ μ X N (hcasL μ hμ X hX N hN)
  · exact weberChain_defect0_of F c _ _ _ _ μ X N (fun k hk => hrowL μ hμ X hX N hN k hk 0)
  · exact weberChain_defect1_of F c _ _ _ _ μ X N (fun k hk => hrowL μ hμ X hX N hN k hk 1)
  · exact weberChain_aBd_of F c _ _ _ _ μ X N (hAL μ hμ X hX N hN)
  · exact weberChain_bBd F c _ _ _ _ μ X N 0 le_rfl

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.bulkChain_defect_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bulkChain_defect_inputs

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.latticeRem2_of_EK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms latticeRem2_of_EK

end FormalResearch.JacobiEigenvectors.Charts
