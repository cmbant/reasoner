module

public import FormalResearch.Special.AiryTailMidpoint
public import FormalResearch.Special.AiryZeroSecondOrder
public import FormalResearch.Special.AiryMomentLimit

/-!
# Tail comparison of the Airy zeros with the continuum counting measure (phase-free)

Notation: `m_k = |a_k|` (`airyZeroAbs`), `κ = (3π/2)^{2/3}` (`airyKap`), `s(ν) = κ ν^{2/3}` (`airyCell`); the zeros sit at
`s(k - 1/4) + O(k^{-4/3})` (`airyZero_cell`, DLMF 9.9.6).  For `t` in the window `t ≥ -(2/3) s(K + 1/4)`:

`|Σ_{k=K+1}^{K+n} 1/(t + m_k) - ∫_{K+1/4}^{K+1/4+n} dν/(t + s(ν))| ≤ C K^{-1/3} (t + s(K+1/4))^{-2}`  (`airy_tail_h`),

uniformly in `n`: the integrand `ν ↦ 1/(t + s(ν))` is convex decreasing, so `AiryTailMidpoint.tail_midpoint` gives a
boundary term, and the zero displacement contributes `Σ k^{-4/3} ≲ K^{-1/3}`.  (E7.6, `pieceTauCoreOf`, Airy part.)
-/

@[expose] public section

open Set MeasureTheory intervalIntegral Filter Topology
open scoped Real

namespace FormalResearch.Special

/-- `κ = (3π/2)^{2/3}`. -/
noncomputable def airyKap : ℝ := (3 * π / 2) ^ (2 / 3 : ℝ)

/-- The continuum zero position `s(ν) = κ ν^{2/3}`. -/
noncomputable def airyCell (ν : ℝ) : ℝ := airyKap * ν ^ (2 / 3 : ℝ)

/-- `m_k = |a_k|`. -/
noncomputable def airyZeroAbs (k : ℕ) : ℝ := -airyZero k

lemma airyKap_pos : 0 < airyKap := by
  unfold airyKap; have := Real.pi_pos; positivity

lemma airyCell_nonneg {ν : ℝ} (hν : 0 ≤ ν) : 0 ≤ airyCell ν := by
  unfold airyCell; have := airyKap_pos; positivity

lemma airyCell_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : airyCell a ≤ airyCell b := by
  unfold airyCell
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha hab (by norm_num)) airyKap_pos.le

lemma airyCell_pos {ν : ℝ} (hν : 0 < ν) : 0 < airyCell ν := by
  unfold airyCell; have := airyKap_pos; positivity

/-- Zero positions: `|m_k - s(k - 1/4)| ≤ C k^{-4/3}` for all `k ≥ 1`. -/
theorem airyZero_cell : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 1 ≤ k →
    |airyZeroAbs k - airyCell ((k : ℝ) - 1 / 4)| ≤ C * (k : ℝ) ^ (-(4 / 3) : ℝ) := by
  obtain ⟨C, hC⟩ := airyZero_delta_exists
  refine ⟨max C 0, le_max_right _ _, fun k hk => ?_⟩
  have h := hC k hk
  have e1 : airyZeroT k ^ (2 / 3 : ℝ) = airyCell ((k : ℝ) - 1 / 4) := by
    unfold airyZeroT airyCell airyKap
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [Real.mul_rpow (by positivity) (by linarith)]
  rw [e1] at h
  have e2 : airyZeroAbs k - airyCell ((k : ℝ) - 1 / 4) = -(airyZero k + airyCell ((k : ℝ) - 1 / 4)) := by
    unfold airyZeroAbs; ring
  rw [e2, abs_neg]
  refine h.trans ?_
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-- Partial sums of the `4/3`-series: `Σ_{j<n} (K+1+j)^{-4/3} ≤ 3 K^{-1/3}`. -/
lemma wn_partial {K : ℕ} (hK : 1 ≤ K) (n : ℕ) :
    ∑ j ∈ Finset.range n, (((K + 1 + j : ℕ) : ℝ)) ^ (-(4 / 3) : ℝ) ≤ 3 * (K : ℝ) ^ (-(1 / 3) : ℝ) := by
  have hpart : ∀ N : ℕ, ∑ j ∈ Finset.range N, (((K + 1 + j : ℕ) : ℝ)) ^ (-(4 / 3) : ℝ) ≤
      3 * ((K : ℝ) ^ (-(1 / 3) : ℝ) - (((N + K : ℕ) : ℝ)) ^ (-(1 / 3) : ℝ)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have := AiryMoment.wn_step (n := N + K) (by omega)
      have e : ((N + 1 + K : ℕ) : ℝ) = ((N + K : ℕ) : ℝ) + 1 := by push_cast; ring
      have e' : ((K + 1 + N : ℕ) : ℝ) = ((N + K : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [e, e']
      linarith only [ih, this]
  refine (hpart n).trans ?_
  have : 0 ≤ (((n + K : ℕ) : ℝ)) ^ (-(1 / 3) : ℝ) := by positivity
  linarith only [this]

/-- `ν ↦ 1/(t + s(ν))` has the derivative `-(2κ/3) ν^{-1/3}/(t + s(ν))²`. -/
lemma hasDerivAt_inv_cell {t ν : ℝ} (hν : 0 < ν) (hts : 0 < t + airyCell ν) :
    HasDerivAt (fun x => 1 / (t + airyCell x))
      (-(2 * airyKap / 3) * ν ^ (-(1 / 3) : ℝ) / (t + airyCell ν) ^ 2) ν := by
  have hs : HasDerivAt (fun x : ℝ => airyKap * x ^ (2 / 3 : ℝ)) (airyKap * ((2 / 3 : ℝ) * ν ^ ((2 / 3 : ℝ) - 1))) ν :=
    (Real.hasDerivAt_rpow_const (Or.inl hν.ne')).const_mul _
  have h := (hs.const_add t).inv hts.ne'
  have e : ∀ x : ℝ, (t + airyCell x)⁻¹ = 1 / (t + airyCell x) := fun x => by simp
  simp only [airyCell] at hts ⊢
  convert h using 1
  · ext x; simp
  · have : (2 / 3 : ℝ) - 1 = -(1 / 3) := by norm_num
    rw [this]; field_simp

theorem airy_tail_h {Cη : ℝ} (hCη : 0 ≤ Cη)
    (hη : ∀ k : ℕ, 1 ≤ k → |airyZeroAbs k - airyCell ((k : ℝ) - 1 / 4)| ≤ Cη * (k : ℝ) ^ (-(4 / 3) : ℝ))
    {K : ℕ} (hK : 1 ≤ K) (hsmall : Cη * (K : ℝ) ^ (-(4 / 3) : ℝ) ≤ airyCell ((K : ℝ) + 1 / 4) / 6)
    {t : ℝ} (ht : -(2 / 3) * airyCell ((K : ℝ) + 1 / 4) ≤ t) (n : ℕ) :
    |∑ j ∈ Finset.range n, 1 / (t + airyZeroAbs (K + 1 + j)) -
        ∫ ν in ((K : ℝ) + 1 / 4)..((K : ℝ) + 1 / 4 + n), 1 / (t + airyCell ν)| ≤
      (airyKap / 6 + 6 * Cη) * (K : ℝ) ^ (-(1 / 3) : ℝ) / (t + airyCell ((K : ℝ) + 1 / 4)) ^ 2 := by
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  set a : ℝ := (K : ℝ) + 1 / 4 with ha
  have ha0 : 0 < a := by rw [ha]; linarith
  have hCa : 0 < airyCell a := airyCell_pos ha0
  set D : ℝ := t + airyCell a with hDdef
  have hD3 : airyCell a / 3 ≤ D := by rw [hDdef]; linarith
  have hDpos : 0 < D := by linarith
  have hge : ∀ ν, a ≤ ν → 0 < ν ∧ D ≤ t + airyCell ν := fun ν hν =>
    ⟨ha0.trans_le hν, by rw [hDdef]; linarith [airyCell_mono ha0.le hν]⟩
  set φ : ℝ → ℝ := fun x => 1 / (t + airyCell x) with hφ
  set φ' : ℝ → ℝ := fun ν => -(2 * airyKap / 3) * ν ^ (-(1 / 3) : ℝ) / (t + airyCell ν) ^ 2 with hφ'
  have hd : ∀ x, a ≤ x → HasDerivAt φ (φ' x) x := fun x hx =>
    hasDerivAt_inv_cell (hge x hx).1 (hDpos.trans_le (hge x hx).2)
  have hm : MonotoneOn φ' (Ici a) := by
    intro x hx y hy hxy
    have hx' := hge x hx
    have hy' := hge y hy
    have h1 : y ^ (-(1 / 3) : ℝ) ≤ x ^ (-(1 / 3) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hx'.1 hxy (by norm_num)
    have hcx : 0 < t + airyCell x := hDpos.trans_le hx'.2
    have hcxy : t + airyCell x ≤ t + airyCell y := by linarith [airyCell_mono hx'.1.le hxy]
    have hk := airyKap_pos
    simp only [hφ']
    rw [neg_mul, neg_mul, neg_div, neg_div, neg_le_neg_iff]
    have : y ^ (-(1 / 3) : ℝ) / (t + airyCell y) ^ 2 ≤ x ^ (-(1 / 3) : ℝ) / (t + airyCell x) ^ 2 := by
      apply div_le_div₀ (Real.rpow_nonneg hx'.1.le _) h1 (pow_pos hcx 2) (pow_le_pow_left₀ hcx.le hcxy 2)
    have h23 : 0 < 2 * airyKap / 3 := by positivity
    calc (2 * airyKap / 3) * y ^ (-(1 / 3) : ℝ) / (t + airyCell y) ^ 2
        = (2 * airyKap / 3) * (y ^ (-(1 / 3) : ℝ) / (t + airyCell y) ^ 2) := by ring
      _ ≤ (2 * airyKap / 3) * (x ^ (-(1 / 3) : ℝ) / (t + airyCell x) ^ 2) := mul_le_mul_of_nonneg_left this h23.le
      _ = _ := by ring
  have hneg : ∀ x, a ≤ x → φ' x ≤ 0 := by
    intro x hx
    have hx' := hge x hx
    have hk := airyKap_pos
    simp only [hφ']
    have : 0 < x ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos hx'.1 _
    have h2 : 0 < (t + airyCell x) ^ 2 := by have := hDpos.trans_le hx'.2; positivity
    rw [neg_mul, neg_div]
    apply neg_nonpos.mpr
    positivity
  obtain ⟨b1, b2⟩ := tail_midpoint hd hm hneg n
  have htan := tangent_le hd hm (c := a) (x := a + 1 / 2) le_rfl (by linarith)
  -- the φ(ν_k)-sum
  have hcent : ∀ j : ℕ, a + 1 / 2 + (j : ℝ) = (((K + 1 + j : ℕ) : ℝ)) - 1 / 4 := fun j => by
    rw [ha]; push_cast; ring
  have hphi_sum : ∑ j ∈ Finset.range n, φ (a + 1 / 2 + j) =
      ∑ j ∈ Finset.range n, 1 / (t + airyCell ((((K + 1 + j : ℕ) : ℝ)) - 1 / 4)) := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [hφ, hcent j]
  -- displacement
  have hdisp : ∀ j : ℕ, |1 / (t + airyZeroAbs (K + 1 + j)) - 1 / (t + airyCell ((((K + 1 + j : ℕ) : ℝ)) - 1 / 4))| ≤
      2 * Cη * (((K + 1 + j : ℕ) : ℝ)) ^ (-(4 / 3) : ℝ) / D ^ 2 := by
    intro j
    have hk1 : 1 ≤ K + 1 + j := by omega
    have hkR : (K : ℝ) + 1 ≤ ((K + 1 + j : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    have hη' := hη (K + 1 + j) hk1
    set kk : ℝ := ((K + 1 + j : ℕ) : ℝ) with hkk
    have hkpos : 0 < kk := by linarith
    have hν : a ≤ kk - 1 / 4 := by rw [ha]; linarith
    have hs := (hge _ hν).2
    have hkp : kk ^ (-(4 / 3) : ℝ) ≤ (K : ℝ) ^ (-(4 / 3) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
    have hηk : Cη * kk ^ (-(4 / 3) : ℝ) ≤ D / 2 := by
      have : Cη * kk ^ (-(4 / 3) : ℝ) ≤ Cη * (K : ℝ) ^ (-(4 / 3) : ℝ) := mul_le_mul_of_nonneg_left hkp hCη
      linarith
    set s := airyCell (kk - 1 / 4) with hsdef
    have hm1 : |airyZeroAbs (K + 1 + j) - s| ≤ D / 2 := hη'.trans hηk
    have hmge : D / 2 ≤ t + airyZeroAbs (K + 1 + j) := by
      have := (abs_le.mp hm1).1
      linarith
    have hspos : 0 < t + s := hDpos.trans_le hs
    have hmpos : 0 < t + airyZeroAbs (K + 1 + j) := by linarith
    rw [div_sub_div _ _ hmpos.ne' hspos.ne', abs_div, abs_of_pos (mul_pos hmpos hspos)]
    have hnum : |1 * (t + s) - (t + airyZeroAbs (K + 1 + j)) * 1| ≤ Cη * kk ^ (-(4 / 3) : ℝ) := by
      have : 1 * (t + s) - (t + airyZeroAbs (K + 1 + j)) * 1 = -(airyZeroAbs (K + 1 + j) - s) := by ring
      rw [this, abs_neg]; exact hη'
    have hden : D * (D / 2) ≤ (t + airyZeroAbs (K + 1 + j)) * (t + s) := by
      have : D ≤ t + s := hs
      calc D * (D / 2) = (D / 2) * D := by ring
        _ ≤ (t + airyZeroAbs (K + 1 + j)) * (t + s) := mul_le_mul hmge this hDpos.le hmpos.le
    calc |1 * (t + s) - (t + airyZeroAbs (K + 1 + j)) * 1| / ((t + airyZeroAbs (K + 1 + j)) * (t + s))
        ≤ (Cη * kk ^ (-(4 / 3) : ℝ)) / (D * (D / 2)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 2 * Cη * kk ^ (-(4 / 3) : ℝ) / D ^ 2 := by field_simp
  have hdisp_sum : |∑ j ∈ Finset.range n, (1 / (t + airyZeroAbs (K + 1 + j)) -
      1 / (t + airyCell ((((K + 1 + j : ℕ) : ℝ)) - 1 / 4)))| ≤ 6 * Cη * (K : ℝ) ^ (-(1 / 3) : ℝ) / D ^ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (fun j _ => hdisp j)).trans ?_
    rw [← Finset.sum_div, ← Finset.mul_sum]
    have := wn_partial hK n
    rw [div_le_div_iff_of_pos_right (by positivity)]
    nlinarith [this]
  have hsplit : ∑ j ∈ Finset.range n, 1 / (t + airyZeroAbs (K + 1 + j)) -
      ∫ ν in a..(a + n), 1 / (t + airyCell ν) =
      ∑ j ∈ Finset.range n, (1 / (t + airyZeroAbs (K + 1 + j)) -
        1 / (t + airyCell ((((K + 1 + j : ℕ) : ℝ)) - 1 / 4))) +
      (∑ j ∈ Finset.range n, φ (a + 1 / 2 + j) - ∫ ν in a..(a + n), φ ν) := by
    rw [hphi_sum, Finset.sum_sub_distrib]
    simp only [hφ]; ring
  rw [hsplit]
  have hmid : |∑ j ∈ Finset.range n, φ (a + 1 / 2 + j) - ∫ ν in a..(a + n), φ ν| ≤
      airyKap / 6 * (K : ℝ) ^ (-(1 / 3) : ℝ) / D ^ 2 := by
    rw [abs_sub_comm, abs_of_nonneg b1]
    have h1 : φ a - φ (a + 1 / 2) ≤ -φ' a / 2 := by linarith
    have h2 : -φ' a = (2 * airyKap / 3) * a ^ (-(1 / 3) : ℝ) / D ^ 2 := by
      simp only [hφ']; ring
    have h3 : a ^ (-(1 / 3) : ℝ) ≤ (K : ℝ) ^ (-(1 / 3) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by rw [ha]; linarith) (by norm_num)
    have hk := airyKap_pos
    have h4 : -φ' a ≤ (2 * airyKap / 3) * (K : ℝ) ^ (-(1 / 3) : ℝ) / D ^ 2 := by
      rw [h2]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
    have h5 : (∑ j ∈ Finset.range n, φ (a + 1 / 2 + j)) = ∑ j ∈ Finset.range n, φ (a + 1 / 2 + j) := rfl
    have : (∫ ν in a..(a + n), φ ν) - ∑ j ∈ Finset.range n, φ (a + 1 / 2 + j) ≤
        (2 * airyKap / 3) * (K : ℝ) ^ (-(1 / 3) : ℝ) / D ^ 2 / 4 := by
      linarith
    calc _ ≤ _ := this
      _ = _ := by ring
  refine (abs_add_le _ _).trans ?_
  have : (airyKap / 6 + 6 * Cη) * (K : ℝ) ^ (-(1 / 3) : ℝ) / D ^ 2 =
      airyKap / 6 * (K : ℝ) ^ (-(1 / 3) : ℝ) / D ^ 2 + 6 * Cη * (K : ℝ) ^ (-(1 / 3) : ℝ) / D ^ 2 := by ring
  rw [this]
  linarith

/-- info: 'FormalResearch.Special.airyZero_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airyZero_cell

/-- info: 'FormalResearch.Special.airy_tail_h' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airy_tail_h

end FormalResearch.Special
