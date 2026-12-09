module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.BulkWeberCorrector

/-!
# Paper J, Phase III P5a: the lattice remainder of the chain symbols changes by `O(h³)` along one step

Source: `eq:tha-AK` (`(E_K)` with `K ≥ 1`: `G_h = G_0 + h² G_2 + O(h⁴)`, `B_h = B_0 + h² B_2 + O(h⁴)`), `thmB.tex` *Local residual*.

The chain symbols of `weberChain` are the lattice symbols `P_h(s) = √((L - s) G_h(s))`, `Q_h(u) = X - B_h(u)` (`weberPP`,
`weberQQ`), which differ from the model symbols `P₀ = bulkP0Ext`, `X - B₀` by `O(h²)` (`weberPP_close`, `weberQQ_close`, `(E_K)` with
any `K`).  For the one-step row difference of the defect (`BulkRowReg`, bullet 5) the difference of this remainder between the
consecutive nodes must be `O(h³)`; this needs `(E_K)` with `K ≥ 1` and the Lipschitz continuity of `G_2`, `B_2`:

* `latticeRem4_of_EK`: `G_h - G_0 - h² G_2 = O(h⁴)`, `B_h - B_0 - h² B_2 = O(h⁴)`, with `G_{2j}, B_{2j}` bounded and `G_0, G_2, B_2`
  Lipschitz on `[0, L]` (`jetReg_bdd_lip`: joint continuity of the jets on the compact `K × [0, L]`);
* `weberPP_shift`, `weberQQ_shift`: `(P_h - P₀)(s + h) - (P_h - P₀)(s) = O(h³)` (`√a - √b = (a - b)/(√a + √b)`) and the same for `Q_h`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Finset
open FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.TheoremA

variable {Par : Type*} [TopologicalSpace Par]

/-- A `C¹` jet family on a compact parameter set is bounded and uniformly Lipschitz on `[0, L]`. -/
lemma jetReg_bdd_lip {f : Par → ℝ → ℝ} {K : Set Par} {L : ℝ} {r : ℕ} (hK : IsCompact K) (_hL : 0 < L)
    (h : JetReg f K L r) (hr : 1 ≤ r) :
    ∃ M Lc : ℝ, 0 ≤ M ∧ 0 ≤ Lc ∧ ∀ μ ∈ K, (∀ s ∈ Icc 0 L, |f μ s| ≤ M) ∧
      ∀ s ∈ Icc 0 L, ∀ s' ∈ Icc 0 L, |f μ s' - f μ s| ≤ Lc * |s' - s| := by
  obtain ⟨M0, hM0⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn (h.2 0 (Nat.zero_le _))
  obtain ⟨M1, hM1⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn (h.2 1 hr)
  refine ⟨max M0 0, max M1 0, le_max_right _ _, le_max_right _ _, fun μ hμ => ⟨fun s hs => ?_, fun s hs s' hs' => ?_⟩⟩
  · have := hM0 (μ, s) ⟨hμ, hs⟩
    simp only [iteratedDerivWithin_zero, Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  · have hd : DifferentiableOn ℝ (f μ) (Icc 0 L) := ((h.1 μ hμ).differentiableOn (by exact_mod_cast Nat.one_le_iff_ne_zero.mp hr))
    have := Convex.norm_image_sub_le_of_norm_derivWithin_le (f := f μ) (C := max M1 0) (s := Icc 0 L) (x := s) (y := s')
      hd (fun x hx => by
        have := hM1 (μ, x) ⟨hμ, hx⟩
        simp only [iteratedDerivWithin_one, Real.norm_eq_abs, Real.norm_eq_abs] at this ⊢
        exact this.trans (le_max_left _ _)) (convex_Icc 0 L) hs hs'
    simpa [Real.norm_eq_abs] using this

/-- **`(E_K^-)` with `K ≥ 1` at order `h³`**: `G_h = G_0 + h² G_2 + O(h³)`, `B_h = B_0 + h² B_2 + O(h³)` on `[0, L]` uniformly on `K`,
with `G_0, G_2, B_0, B_2` bounded and `G_0, G_2, B_0, B_2` Lipschitz on `[0, L]`. -/
theorem latticeRem3_of_EK {F : SymbolFamily Par} {K : Set Par} {Kidx r : ℕ} (hK : IsCompact K)
    (hE : EK F K Kidx r) (hk : 1 ≤ Kidx) :
    ∃ C M Lc : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ 0 ≤ Lc ∧ ∀ μ ∈ K,
      (∀ N : ℕ, ∀ s ∈ Icc 0 F.L, |F.Gh μ (F.step N) s - F.G 0 μ s - F.step N ^ 2 * F.G 2 μ s| ≤ C * F.step N ^ 3 ∧
        |F.Bh μ (F.step N) s - F.B 0 μ s - F.step N ^ 2 * F.B 2 μ s| ≤ C * F.step N ^ 3) ∧
      (∀ s ∈ Icc 0 F.L, |F.G 0 μ s| ≤ M ∧ |F.G 2 μ s| ≤ M ∧ |F.B 0 μ s| ≤ M ∧ |F.B 2 μ s| ≤ M) ∧
      (∀ s ∈ Icc 0 F.L, ∀ s' ∈ Icc 0 F.L, |F.G 0 μ s' - F.G 0 μ s| ≤ Lc * |s' - s| ∧ |F.G 2 μ s' - F.G 2 μ s| ≤ Lc * |s' - s| ∧
        |F.B 0 μ s' - F.B 0 μ s| ≤ Lc * |s' - s| ∧ |F.B 2 μ s' - F.B 2 μ s| ≤ Lc * |s' - s|) := by
  obtain ⟨k, rfl⟩ : ∃ k, Kidx = k + 1 := ⟨Kidx - 1, by omega⟩
  obtain ⟨C, hC⟩ := hE.rem
  have hLp : 0 < F.L := F.L_pos
  have hr14 : 14 ≤ r := (le_max_left 14 _).trans hE.budget
  -- bounds of all the even jets
  have hcont : ContinuousOn (fun p : Par × ℝ => ∑ j ∈ range (k + 2),
      (|F.G (2 * j) p.1 p.2| + |F.B (2 * j) p.1 p.2|)) (K ×ˢ Icc 0 F.L) := by
    refine continuousOn_finsetSum _ fun j hj => ?_
    have hj' : j ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1 := ((hE.reg j hj').1.2 0 (Nat.zero_le _))
    have h2 := ((hE.reg j hj').2.2 0 (Nat.zero_le _))
    simp only [iteratedDerivWithin_zero] at h1 h2
    exact (h1.abs).add (h2.abs)
  obtain ⟨M, hM⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn hcont
  have hMb : ∀ μ ∈ K, ∀ s ∈ Icc 0 F.L, ∀ j ∈ range (k + 2), |F.G (2 * j) μ s| ≤ M ∧ |F.B (2 * j) μ s| ≤ M := by
    intro μ hμ s hs j hj
    have h1 := hM (μ, s) ⟨hμ, hs⟩
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun j _ => by positivity)] at h1
    have h2 := Finset.single_le_sum (f := fun j => |F.G (2 * j) μ s| + |F.B (2 * j) μ s|)
      (fun j _ => by positivity) hj
    constructor <;> linarith [abs_nonneg (F.G (2 * j) μ s), abs_nonneg (F.B (2 * j) μ s)]
  -- Lipschitz bounds of `G₀, G₂, B₀, B₂`
  have hj1 : 1 ≤ k + 1 := by omega
  obtain ⟨MG0, LG0, hMG0, hLG0, hG0⟩ := jetReg_bdd_lip hK hLp (hE.reg 0 (by omega)).1 (by omega : 1 ≤ r - 5 * 0)
  obtain ⟨MG2, LG2, hMG2, hLG2, hG2⟩ := jetReg_bdd_lip hK hLp (hE.reg 1 hj1).1 (by omega : 1 ≤ r - 5 * 1)
  obtain ⟨MB0, LB0, hMB0, hLB0, hB0⟩ := jetReg_bdd_lip hK hLp (hE.reg 0 (by omega)).2 (by omega : 1 ≤ r - 5 * 0)
  obtain ⟨MB2, LB2, hMB2, hLB2, hB2⟩ := jetReg_bdd_lip hK hLp (hE.reg 1 hj1).2 (by omega : 1 ≤ r - 5 * 1)
  have key : ∀ (f : ℕ → Par → ℝ → ℝ) (μ : Par) (s : ℝ) (Fh h : ℝ), 0 < h → h ≤ F.L →
      (∀ j ∈ range (k + 2), |f (2 * j) μ s| ≤ M) →
      |Fh - ∑ j ∈ range (k + 2), h ^ (2 * j) * f (2 * j) μ s| ≤ C * h ^ max (2 * (k + 1) + 1) 2 →
      |Fh - f 0 μ s - h ^ 2 * f 2 μ s| ≤ (C * F.L ^ (2 * k) + (∑ j ∈ range k, F.L ^ (2 * j + 1)) * M) * h ^ 3 := by
    intro f μ s Fh h hh hhL hf hrem
    have hpow : ∀ n : ℕ, h ^ (2 * n + 4) ≤ F.L ^ (2 * n + 1) * h ^ 3 := fun n => by
      rw [show 2 * n + 4 = (2 * n + 1) + 3 by omega, pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh.le hhL _) (by positivity)
    have hpow_rem : h ^ max (2 * (k + 1) + 1) 2 ≤ F.L ^ (2 * k) * h ^ 3 := by
      rw [show max (2 * (k + 1) + 1) 2 = 2 * k + 3 by omega, pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh.le hhL _) (by positivity)
    have hsplit : ∑ j ∈ range (k + 2), h ^ (2 * j) * f (2 * j) μ s =
        f 0 μ s + h ^ 2 * f 2 μ s + ∑ j ∈ range k, h ^ (2 * j + 4) * f (2 * (j + 2)) μ s := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have : ∀ j : ℕ, h ^ (2 * (j + 1 + 1)) * f (2 * (j + 1 + 1)) μ s = h ^ (2 * j + 4) * f (2 * (j + 2)) μ s := fun j => by
        rw [show 2 * (j + 1 + 1) = 2 * j + 4 from by omega]
      simp only [this]
      norm_num
      ring
    have e : Fh - f 0 μ s - h ^ 2 * f 2 μ s = (Fh - ∑ j ∈ range (k + 2), h ^ (2 * j) * f (2 * j) μ s) +
        ∑ j ∈ range k, h ^ (2 * j + 4) * f (2 * (j + 2)) μ s := by
      rw [hsplit]; ring
    have hsum : |∑ j ∈ range k, h ^ (2 * j + 4) * f (2 * (j + 2)) μ s| ≤ (∑ j ∈ range k, F.L ^ (2 * j + 1)) * M * h ^ 3 := by
      calc _ ≤ ∑ j ∈ range k, |h ^ (2 * j + 4) * f (2 * (j + 2)) μ s| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ range k, F.L ^ (2 * j + 1) * h ^ 3 * M := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [abs_mul, abs_of_pos (by positivity)]
            exact mul_le_mul (hpow j) (hf (j + 2) (by
              have := Finset.mem_range.mp hj; exact Finset.mem_range.mpr (by omega))) (abs_nonneg _) (by positivity)
        _ = _ := by rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
    have hC0 : 0 ≤ C := by
      have := (abs_nonneg _).trans hrem
      by_contra hneg
      replace hneg := not_le.mp hneg
      have hp : 0 < h ^ max (2 * (k + 1) + 1) 2 := by positivity
      nlinarith
    have hmain : C * h ^ max (2 * (k + 1) + 1) 2 ≤ C * F.L ^ (2 * k) * h ^ 3 := by
      nlinarith
    rw [e]
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ C * h ^ max (2 * (k + 1) + 1) 2 + (∑ j ∈ range k, F.L ^ (2 * j + 1)) * M * h ^ 3 := add_le_add hrem hsum
      _ ≤ _ := by nlinarith
  have hsumL : 0 ≤ ∑ j ∈ range k, F.L ^ (2 * j + 1) := Finset.sum_nonneg fun j _ => by positivity
  refine ⟨|C| * F.L ^ (2 * k) + (∑ j ∈ range k, F.L ^ (2 * j + 1)) * |M|, max (max MG0 MG2) (max MB0 MB2),
    max (max LG0 LG2) (max LB0 LB2), by positivity, le_max_of_le_left (le_max_of_le_left hMG0),
    le_max_of_le_left (le_max_of_le_left hLG0), fun μ hμ => ⟨fun N s hs => ?_, fun s hs => ?_, fun s hs s' hs' => ?_⟩⟩
  · have hh : 0 < F.step N := FormalResearch.JB.stepSize_pos F.L_pos N
    have hhL : F.step N ≤ F.L := by
      unfold SymbolFamily.step FormalResearch.JB.stepSize
      rw [div_le_iff₀ (by positivity)]
      nlinarith [F.L_pos, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    have hcmp : C * F.L ^ (2 * k) + (∑ j ∈ range k, F.L ^ (2 * j + 1)) * M ≤
        |C| * F.L ^ (2 * k) + (∑ j ∈ range k, F.L ^ (2 * j + 1)) * |M| := by
      have := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity : 0 ≤ F.L ^ (2 * k))
      have := mul_le_mul_of_nonneg_left (le_abs_self M) hsumL
      linarith
    have h3 : (0 : ℝ) ≤ F.step N ^ 3 := by positivity
    exact ⟨(key F.G μ s _ _ hh hhL (fun j hj => (hMb μ hμ s hs j hj).1) (hC μ hμ N s hs).1).trans
        (mul_le_mul_of_nonneg_right hcmp h3),
      (key F.B μ s _ _ hh hhL (fun j hj => (hMb μ hμ s hs j hj).2) (hC μ hμ N s hs).2).trans
        (mul_le_mul_of_nonneg_right hcmp h3)⟩
  · have a := (hG0 μ hμ).1 s hs
    have b := (hG2 μ hμ).1 s hs
    have c := (hB0 μ hμ).1 s hs
    have d := (hB2 μ hμ).1 s hs
    exact ⟨a.trans (by simp), b.trans (by simp), c.trans (by simp), d.trans (by simp)⟩
  · have a := (hG0 μ hμ).2 s hs s' hs'
    have b := (hG2 μ hμ).2 s hs s' hs'
    have c := (hB0 μ hμ).2 s hs s' hs'
    have d := (hB2 μ hμ).2 s hs s' hs'
    have hn : 0 ≤ |s' - s| := abs_nonneg _
    exact ⟨a.trans (mul_le_mul_of_nonneg_right (by simp) hn), b.trans (mul_le_mul_of_nonneg_right (by simp) hn),
      c.trans (mul_le_mul_of_nonneg_right (by simp) hn), d.trans (mul_le_mul_of_nonneg_right (by simp) hn)⟩

/-- **The `Q_h` remainder changes by `O(h³)` along one step** (`(E_K)`, `K ≥ 1`). -/
theorem weberQQ_shift {F : SymbolFamily Par} {K : Set Par} {Kidx r : ℕ} (hK : IsCompact K) (hE : EK F K Kidx r)
    (hk : 1 ≤ Kidx) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ ∈ K, ∀ N : ℕ, F.step N ≤ 1 → ∀ (X u : ℝ), u ∈ Icc 0 F.L → u + F.step N ∈ Icc 0 F.L →
      |(weberQQ F μ N X (u + F.step N) (F.step N) - (X - F.B 0 μ (u + F.step N))) -
        (weberQQ F μ N X u (F.step N) - (X - F.B 0 μ u))| ≤ C * F.step N ^ 3 := by
  obtain ⟨C4, M, Lc, hC4, hM, hLc, H⟩ := latticeRem3_of_EK hK hE hk
  refine ⟨Lc + 2 * C4, by positivity, fun μ hμ N hN X u hu hu' => ?_⟩
  have hh : 0 < F.step N := FormalResearch.JB.stepSize_pos F.L_pos N
  set h := F.step N with hhdef
  obtain ⟨hrem, -, hLip⟩ := H μ hμ
  have r1 := (hrem N u hu).2
  have r2 := (hrem N (u + h) hu').2
  have l := (hLip u hu (u + h) hu').2.2.2
  rw [show u + h - u = h by ring, abs_of_pos hh] at l
  have eQ : ∀ y : ℝ, weberQQ F μ N X y h = X - F.Bh μ h y := fun y => by
    unfold weberQQ; simp [hhdef]
  rw [eQ, eQ]
  have e : (X - F.Bh μ h (u + h) - (X - F.B 0 μ (u + h))) - (X - F.Bh μ h u - (X - F.B 0 μ u)) =
      -((F.Bh μ h (u + h) - F.B 0 μ (u + h) - h ^ 2 * F.B 2 μ (u + h)) -
        (F.Bh μ h u - F.B 0 μ u - h ^ 2 * F.B 2 μ u)) - h ^ 2 * (F.B 2 μ (u + h) - F.B 2 μ u) := by ring
  rw [e]
  have h2 : 0 ≤ h ^ 2 := by positivity
  calc _ ≤ |(F.Bh μ h (u + h) - F.B 0 μ (u + h) - h ^ 2 * F.B 2 μ (u + h)) -
        (F.Bh μ h u - F.B 0 μ u - h ^ 2 * F.B 2 μ u)| + |h ^ 2 * (F.B 2 μ (u + h) - F.B 2 μ u)| := by
        refine (abs_sub _ _).trans ?_
        rw [abs_neg]
    _ ≤ (C4 * h ^ 3 + C4 * h ^ 3) + h ^ 2 * (Lc * h) := by
        refine add_le_add ((abs_sub _ _).trans (add_le_add r2 r1)) ?_
        rw [abs_mul, abs_of_nonneg h2]
        exact mul_le_mul_of_nonneg_left l h2
    _ = (Lc + 2 * C4) * h ^ 3 := by ring

/-- The ratio form of the difference of square roots. -/
lemma sqrt_ratio_diff {a1 a2 b1 b2 m : ℝ} (hm : 0 < m) (ha1 : m ≤ a1) (ha2 : m ≤ a2) (hb1 : m ≤ b1) (hb2 : m ≤ b2) :
    |(Real.sqrt a2 - Real.sqrt b2) - (Real.sqrt a1 - Real.sqrt b1)| ≤
      |(a2 - b2) - (a1 - b1)| / (2 * Real.sqrt m) + |a1 - b1| * (|a2 - a1| + |b2 - b1|) / (4 * Real.sqrt m ^ 3) := by
  set q := Real.sqrt m with hqdef
  have hq : 0 < q := Real.sqrt_pos.mpr hm
  have sa1 : q ≤ Real.sqrt a1 := Real.sqrt_le_sqrt ha1
  have sa2 : q ≤ Real.sqrt a2 := Real.sqrt_le_sqrt ha2
  have sb1 : q ≤ Real.sqrt b1 := Real.sqrt_le_sqrt hb1
  have sb2 : q ≤ Real.sqrt b2 := Real.sqrt_le_sqrt hb2
  have pa1 : 0 < a1 := lt_of_lt_of_le hm ha1
  have pa2 : 0 < a2 := lt_of_lt_of_le hm ha2
  have pb1 : 0 < b1 := lt_of_lt_of_le hm hb1
  have pb2 : 0 < b2 := lt_of_lt_of_le hm hb2
  set D1 := Real.sqrt a1 + Real.sqrt b1 with hD1
  set D2 := Real.sqrt a2 + Real.sqrt b2 with hD2
  have hD1q : 2 * q ≤ D1 := by rw [hD1]; linarith
  have hD2q : 2 * q ≤ D2 := by rw [hD2]; linarith
  have hD1p : 0 < D1 := by linarith
  have hD2p : 0 < D2 := by linarith
  have e1 : Real.sqrt a1 - Real.sqrt b1 = (a1 - b1) / D1 := by
    rw [eq_div_iff hD1p.ne', hD1]; nlinarith [Real.sq_sqrt pa1.le, Real.sq_sqrt pb1.le]
  have e2 : Real.sqrt a2 - Real.sqrt b2 = (a2 - b2) / D2 := by
    rw [eq_div_iff hD2p.ne', hD2]; nlinarith [Real.sq_sqrt pa2.le, Real.sq_sqrt pb2.le]
  have key : (Real.sqrt a2 - Real.sqrt b2) - (Real.sqrt a1 - Real.sqrt b1) =
      ((a2 - b2) - (a1 - b1)) / D2 + (a1 - b1) * (D1 - D2) / (D1 * D2) := by
    rw [e1, e2]; field_simp; ring
  have hdiff : |D1 - D2| ≤ (|a2 - a1| + |b2 - b1|) / q := by
    have t1 : |Real.sqrt a1 - Real.sqrt a2| ≤ |a1 - a2| / q := by
      refine (abs_sqrt_sub_sqrt_le pa2).trans ?_
      exact div_le_div_of_nonneg_left (abs_nonneg _) hq sa2
    have t2 : |Real.sqrt b1 - Real.sqrt b2| ≤ |b1 - b2| / q := by
      refine (abs_sqrt_sub_sqrt_le pb2).trans ?_
      exact div_le_div_of_nonneg_left (abs_nonneg _) hq sb2
    have : D1 - D2 = (Real.sqrt a1 - Real.sqrt a2) + (Real.sqrt b1 - Real.sqrt b2) := by rw [hD1, hD2]; ring
    rw [this, abs_sub_comm a2 a1, abs_sub_comm b2 b1]
    exact (abs_add_le _ _).trans (by rw [add_div]; exact add_le_add t1 t2)
  rw [key]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos hD2p]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hD2q
  · rw [abs_div, abs_mul, abs_of_pos (mul_pos hD1p hD2p)]
    have h4 : 4 * q ^ 2 ≤ D1 * D2 := by nlinarith
    calc |a1 - b1| * |D1 - D2| / (D1 * D2) ≤ |a1 - b1| * ((|a2 - a1| + |b2 - b1|) / q) / (4 * q ^ 2) := by
          refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)) (by positivity) h4
      _ = _ := by field_simp

/-- The pure-real core of `weberPP_shift`. -/
lemma pp_shift_core {L s h m q M C4 Lc Gh1 Gh2 G1 G2 : ℝ} (hLp : 0 < L) (hs : 0 ≤ s) (hsh : s + h ≤ L)
    (hh : 0 < h) (hh1 : h < 1) (hM : 0 ≤ M) (hC4 : 0 ≤ C4) (hLc : 0 ≤ Lc) (hm : 0 < m) (hqdef : q = Real.sqrt m)
    (hq : 0 < q)
    (ha1 : m ≤ (L - s) * Gh1) (ha2 : m ≤ (L - (s + h)) * Gh2) (hb1 : m ≤ (L - s) * G1)
    (hb2 : m ≤ (L - (s + h)) * G2)
    (hΔ1 : |Gh1 - G1| ≤ (M + C4) * h ^ 2) (hΔ2 : |Gh2 - G2| ≤ (M + C4) * h ^ 2)
    (hΔd : |(Gh2 - G2) - (Gh1 - G1)| ≤ (Lc + 2 * C4) * h ^ 3) (hM2 : |G2| ≤ M)
    (hLipG : |G2 - G1| ≤ Lc * h) :
    |(Real.sqrt ((L - (s + h)) * Gh2) - Real.sqrt ((L - (s + h)) * G2)) -
        (Real.sqrt ((L - s) * Gh1) - Real.sqrt ((L - s) * G1))| ≤
      (((M + C4 + L * (Lc + 2 * C4)) / (2 * q) +
        (L * (M + C4)) * (((M + L * Lc) + (M + C4 + L * (Lc + 2 * C4))) + (M + L * Lc)) / (4 * q ^ 3))) * h ^ 3 := by
  set CN3 : ℝ := M + C4 + L * (Lc + 2 * C4) with hCN3
  set CN2 : ℝ := L * (M + C4) with hCN2
  set B1 : ℝ := M + L * Lc with hB1
  have hLs : 0 ≤ L - s := by linarith
  have hLs' : L - s ≤ L := by linarith
  have hCN3p : 0 ≤ CN3 := by rw [hCN3]; positivity
  have hCN2p : 0 ≤ CN2 := by rw [hCN2]; positivity
  have hB1p : 0 ≤ B1 := by rw [hB1]; positivity
  have hh3 : h ^ 3 ≤ h := by nlinarith [pow_pos hh 2, mul_pos hh hh]
  have hs1 := sqrt_ratio_diff (a1 := (L - s) * Gh1) (a2 := (L - (s + h)) * Gh2)
    (b1 := (L - s) * G1) (b2 := (L - (s + h)) * G2) (m := m) hm
    ha1 ha2 hb1 hb2
  rw [← hqdef] at hs1
  have hN1 : |(L - s) * Gh1 - (L - s) * G1| ≤ CN2 * h ^ 2 := by
    rw [show (L - s) * Gh1 - (L - s) * G1 = (L - s) * (Gh1 - G1) by ring,
      abs_mul, abs_of_nonneg hLs, hCN2]
    have := mul_le_mul hLs' hΔ1 (abs_nonneg _) hLp.le
    nlinarith [this]
  have hN2 : |((L - (s + h)) * Gh2 - (L - (s + h)) * G2) -
      ((L - s) * Gh1 - (L - s) * G1)| ≤ CN3 * h ^ 3 := by
    have e : ((L - (s + h)) * Gh2 - (L - (s + h)) * G2) -
      ((L - s) * Gh1 - (L - s) * G1) =
        (L - s) * ((Gh2 - G2) - (Gh1 - G1)) -
          h * (Gh2 - G2) := by ring
    rw [e]
    have t1 : |(L - s) * ((Gh2 - G2) - (Gh1 - G1))| ≤
        L * ((Lc + 2 * C4) * h ^ 3) := by
      rw [abs_mul, abs_of_nonneg hLs]
      exact mul_le_mul hLs' hΔd (abs_nonneg _) hLp.le
    have t2 : |h * (Gh2 - G2)| ≤ h * ((M + C4) * h ^ 2) := by
      rw [abs_mul, abs_of_pos hh]
      exact mul_le_mul_of_nonneg_left hΔ2 hh.le
    refine (abs_sub _ _).trans ((add_le_add t1 t2).trans ?_)
    rw [hCN3]; exact le_of_eq (by ring)
  have hbb : |((L - (s + h)) * G2) - ((L - s) * G1)| ≤ B1 * h := by
    have e : ((L - (s + h)) * G2) - ((L - s) * G1) =
        (L - s) * (G2 - G1) - h * G2 := by ring
    have l := hLipG
    have t1 : |(L - s) * (G2 - G1)| ≤ L * (Lc * h) := by
      rw [abs_mul, abs_of_nonneg hLs]
      exact mul_le_mul hLs' l (abs_nonneg _) hLp.le
    have t2 : |h * G2| ≤ h * M := by
      rw [abs_mul, abs_of_pos hh]
      exact mul_le_mul_of_nonneg_left (hM2) hh.le
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add t1 t2).trans ?_)
    rw [hB1]; exact le_of_eq (by ring)
  have haa : |((L - (s + h)) * Gh2) - ((L - s) * Gh1)| ≤ (B1 + CN3) * h := by
    have e : ((L - (s + h)) * Gh2) - ((L - s) * Gh1) =
        (((L - (s + h)) * G2) - ((L - s) * G1)) +
        (((L - (s + h)) * Gh2 - (L - (s + h)) * G2) -
          ((L - s) * Gh1 - (L - s) * G1)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add hbb hN2).trans ?_)
    nlinarith [mul_le_mul_of_nonneg_left hh3 hCN3p]
  have hq3 : 0 < 4 * q ^ 3 := by positivity
  have hq2 : 0 < 2 * q := by positivity
  refine hs1.trans ?_
  have f1 : |((L - (s + h)) * Gh2 - (L - (s + h)) * G2) -
      ((L - s) * Gh1 - (L - s) * G1)| / (2 * q) ≤ CN3 * h ^ 3 / (2 * q) :=
    div_le_div_of_nonneg_right hN2 hq2.le
  have f2 : |(L - s) * Gh1 - (L - s) * G1| *
      (|(L - (s + h)) * Gh2 - (L - s) * Gh1| +
        |(L - (s + h)) * G2 - (L - s) * G1|) / (4 * q ^ 3) ≤
      CN2 * h ^ 2 * (((B1 + CN3) + B1) * h) / (4 * q ^ 3) := by
    refine div_le_div_of_nonneg_right ?_ hq3.le
    exact mul_le_mul hN1 (by linarith) (by positivity) (by positivity)
  refine (add_le_add f1 f2).trans (le_of_eq ?_)
  field_simp


/-- **The `P_h` remainder changes by `O(h³)` along one step** (`(E_K)`, `K ≥ 1`; `h` small so that `G_h` stays above `g_*/2`). -/
theorem weberPP_shift {F : SymbolFamily Par} {K : Set Par} {Kidx r : ℕ} {gs T : ℝ} (hK : IsCompact K)
    (hE : EK F K Kidx r) (hk : 1 ≤ Kidx) (hG : ∀ μ ∈ K, ∀ s ∈ Icc 0 F.L, gs ≤ F.G 0 μ s) (hgs : 0 < gs)
    (hT : T < F.L) :
    ∃ C δ0 : ℝ, 0 < δ0 ∧ 0 ≤ C ∧ ∀ μ ∈ K, ∀ N : ℕ, F.step N < δ0 → ∀ s : ℝ, 0 ≤ s → s + F.step N ≤ T →
      |(weberPP F μ N (s + F.step N) (F.step N) - bulkP0Ext F μ (s + F.step N)) -
        (weberPP F μ N s (F.step N) - bulkP0Ext F μ s)| ≤ C * F.step N ^ 3 := by
  obtain ⟨C4, M, Lc, hC4, hM, hLc, H⟩ := latticeRem3_of_EK hK hE hk
  have hLp : 0 < F.L := F.L_pos
  obtain ⟨m, hmdef⟩ : ∃ m, m = (F.L - T) * gs / 2 := ⟨_, rfl⟩
  have hm : 0 < m := by rw [hmdef]; have : 0 < F.L - T := by linarith
                        positivity
  obtain ⟨q, hqdef⟩ : ∃ q, q = Real.sqrt m := ⟨_, rfl⟩
  have hq : 0 < q := by rw [hqdef]; exact Real.sqrt_pos.mpr hm
  set CN3 : ℝ := M + C4 + F.L * (Lc + 2 * C4) with hCN3
  set CN2 : ℝ := F.L * (M + C4) with hCN2
  set B1 : ℝ := M + F.L * Lc with hB1
  refine ⟨CN3 / (2 * q) + CN2 * ((B1 + CN3) + B1) / (4 * q ^ 3), min 1 (gs / (2 * (M + C4) + 2)),
    lt_min one_pos (by positivity), by positivity, fun μ hμ N hN s hs hsT => ?_⟩
  have hh : 0 < F.step N := FormalResearch.JB.stepSize_pos F.L_pos N
  set h := F.step N with hhdef
  have hh1 : h < 1 := lt_of_lt_of_le hN (min_le_left _ _)
  have hh2 : h < gs / (2 * (M + C4) + 2) := lt_of_lt_of_le hN (min_le_right _ _)
  have hx : s ∈ Icc 0 F.L := ⟨hs, by linarith⟩
  have hx' : s + h ∈ Icc 0 F.L := ⟨by linarith, by linarith⟩
  obtain ⟨hrem, hbd, hLip⟩ := H μ hμ
  -- the remainder `ΔG = G_h - G_0`
  have hΔ : ∀ y ∈ Icc 0 F.L, |F.Gh μ h y - F.G 0 μ y| ≤ (M + C4) * h ^ 2 := by
    intro y hy
    have r1 := (hrem N y hy).1
    have b1 := (hbd y hy).2.1
    have e : F.Gh μ h y - F.G 0 μ y = (F.Gh μ h y - F.G 0 μ y - h ^ 2 * F.G 2 μ y) + h ^ 2 * F.G 2 μ y := by ring
    have h3 : h ^ 3 ≤ h ^ 2 := pow_le_pow_of_le_one hh.le hh1.le (by norm_num)
    rw [e]
    calc _ ≤ |F.Gh μ h y - F.G 0 μ y - h ^ 2 * F.G 2 μ y| + |h ^ 2 * F.G 2 μ y| := abs_add_le _ _
      _ ≤ C4 * h ^ 3 + h ^ 2 * M := by
          refine add_le_add r1 ?_
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left b1 (by positivity)
      _ ≤ (M + C4) * h ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left h3 hC4]
  have hΔd : |(F.Gh μ h (s + h) - F.G 0 μ (s + h)) - (F.Gh μ h s - F.G 0 μ s)| ≤ (Lc + 2 * C4) * h ^ 3 := by
    have r1 := (hrem N s hx).1
    have r2 := (hrem N (s + h) hx').1
    have l := (hLip s hx (s + h) hx').2.1
    rw [show s + h - s = h by ring, abs_of_pos hh] at l
    have e : (F.Gh μ h (s + h) - F.G 0 μ (s + h)) - (F.Gh μ h s - F.G 0 μ s) =
        ((F.Gh μ h (s + h) - F.G 0 μ (s + h) - h ^ 2 * F.G 2 μ (s + h)) -
          (F.Gh μ h s - F.G 0 μ s - h ^ 2 * F.G 2 μ s)) + h ^ 2 * (F.G 2 μ (s + h) - F.G 2 μ s) := by ring
    have h2 : 0 ≤ h ^ 2 := by positivity
    rw [e]
    calc _ ≤ |(F.Gh μ h (s + h) - F.G 0 μ (s + h) - h ^ 2 * F.G 2 μ (s + h)) -
          (F.Gh μ h s - F.G 0 μ s - h ^ 2 * F.G 2 μ s)| + |h ^ 2 * (F.G 2 μ (s + h) - F.G 2 μ s)| := abs_add_le _ _
      _ ≤ (C4 * h ^ 3 + C4 * h ^ 3) + h ^ 2 * (Lc * h) := by
          refine add_le_add ((abs_sub _ _).trans (add_le_add r2 r1)) ?_
          rw [abs_mul, abs_of_nonneg h2]
          exact mul_le_mul_of_nonneg_left l h2
      _ = (Lc + 2 * C4) * h ^ 3 := by ring
  -- the lower bounds `a, b ≥ m`
  have hsmall : (M + C4) * h ^ 2 ≤ gs / 2 := by
    have h5 : h * (2 * (M + C4) + 2) < gs := by rwa [lt_div_iff₀ (by positivity)] at hh2
    have : h ^ 2 ≤ h := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ M + C4)]
  have hb_lb : ∀ y : ℝ, 0 ≤ y → y ≤ T → m ≤ (F.L - y) * F.G 0 μ y := fun y hy0 hyT => by
    have hy : y ∈ Icc 0 F.L := ⟨hy0, by linarith⟩
    have := hG μ hμ y hy
    rw [hmdef]
    have h1 : F.L - T ≤ F.L - y := by linarith
    nlinarith [mul_le_mul h1 this hgs.le (by linarith : 0 ≤ F.L - y)]
  have ha_lb : ∀ y : ℝ, 0 ≤ y → y ≤ T → m ≤ (F.L - y) * F.Gh μ h y := fun y hy0 hyT => by
    have hy : y ∈ Icc 0 F.L := ⟨hy0, by linarith⟩
    have g1 := hG μ hμ y hy
    have g2 := hΔ y hy
    have g3 : gs / 2 ≤ F.Gh μ h y := by
      have := (abs_le.mp g2).1
      linarith
    rw [hmdef]
    have h1 : F.L - T ≤ F.L - y := by linarith
    nlinarith [mul_le_mul h1 g3 (by linarith) (by linarith : 0 ≤ F.L - y)]
  have hsT0 : s ≤ T := by linarith
  -- unfold the symbols
  have ePP : ∀ y : ℝ, 0 ≤ y → weberPP F μ N y h = Real.sqrt ((F.L - y) * F.Gh μ h y) := fun y hy => by
    simp [weberPP, hy, hhdef]
  have eP0 : ∀ y : ℝ, 0 ≤ y → bulkP0Ext F μ y = Real.sqrt ((F.L - y) * F.G 0 μ y) := fun y hy => bulkP0Ext_eq F μ hy
  rw [ePP (s + h) (by linarith), ePP s hs, eP0 (s + h) (by linarith), eP0 s hs]
  have := pp_shift_core (L := F.L) (s := s) (h := h) (m := m) (q := q) (M := M) (C4 := C4) (Lc := Lc)
    (Gh1 := F.Gh μ h s) (Gh2 := F.Gh μ h (s + h)) (G1 := F.G 0 μ s) (G2 := F.G 0 μ (s + h)) hLp hs
    (by linarith) hh hh1 hM hC4 hLc hm hqdef hq (ha_lb s hs hsT0) (ha_lb (s + h) (by linarith) hsT)
    (hb_lb s hs hsT0) (hb_lb (s + h) (by linarith) hsT) (hΔ s hx) (hΔ (s + h) hx') hΔd
    ((hbd (s + h) hx').1) (by simpa [show s + h - s = h by ring, abs_of_pos hh] using (hLip s hx (s + h) hx').1)
  convert this using 2

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.latticeRem3_of_EK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms latticeRem3_of_EK

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.weberQQ_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weberQQ_shift

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.weberPP_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weberPP_shift

end FormalResearch.JacobiEigenvectors.Charts
