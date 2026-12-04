module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Dphi

/-!
# FIVE-U package E1, the exact CFU coordinate `M_c` and the shifted quantiles (Lemma C11 (1), `cts:Mc-scales`)

`M_c(x) = c' N(x) + δφ_δ(x)/(2π)` is continuous on `[ξ_*, ∞)`, `M_c(ξ_*) = 0`, and is `C²` on `(ξ_*, ∞)` with
`M_c' = c' ρ_U/2 + δφ_δ'/(2π)`, `M_c'' = c' ρ_U'/2 + δφ_δ''/(2π)` (`cumulN' = ρ_U/2`).  For `c'` large the first
crossing `χ^sh_a = sInf {x ≥ ξ_* : a - 1/4 ≤ M_c(x)}` (`a ≥ 1`) satisfies `ξ_* < χ^sh_a`, `M_c(χ^sh_a) = a - 1/4`
(first clause of `E1`) and `(a - 1/4)/2 ≤ c' N(χ^sh_a) ≤ (3/2)(a - 1/4)`, because `|δφ_δ| ≤ C_0` and
`|δφ_δ| ≤ C √r`.  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE1
open OuterStrip UpperDesign FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb

/-! ### 1. The cutoff `δ = K_δ c^{-1} log c` -/

lemma delta_nonneg (P : CutoffParams) {c : ℝ} (hc : 1 ≤ c) : 0 ≤ delta P c := by
  unfold delta
  have := P.Kδ_pos
  have h1 : 0 ≤ Real.log c := Real.log_nonneg hc
  have h2 : 0 ≤ c ^ (-1 : ℝ) := Real.rpow_nonneg (by linarith) _
  positivity

lemma delta_le (P : CutoffParams) {c : ℝ} (hc : 1 ≤ c) : delta P c ≤ 2 * P.Kδ / √c := by
  unfold delta
  have hK := P.Kδ_pos
  have hc0 : 0 < c := by linarith
  have hlog : Real.log c ≤ 2 * √c := by
    have h1 : Real.log (√c) ≤ √c - 1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hc0)
    have h2 : Real.log (√c) = Real.log c / 2 := by
      rw [Real.log_sqrt hc0.le]
    linarith
  have hsq : 0 < √c := Real.sqrt_pos.mpr hc0
  have hcs : c = √c * √c := (Real.mul_self_sqrt hc0.le).symm
  rw [Real.rpow_neg_one, mul_assoc, mul_comm (c⁻¹), ← mul_assoc]
  have h3 : Real.log c * c⁻¹ ≤ 2 / √c := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ hc0 hsq]
    nlinarith [hlog, hsq]
  calc P.Kδ * Real.log c * c⁻¹ = P.Kδ * (Real.log c * c⁻¹) := by ring
    _ ≤ P.Kδ * (2 / √c) := mul_le_mul_of_nonneg_left h3 hK.le
    _ = 2 * P.Kδ / √c := by ring

/-- For `c ≥ (8 K_δ)² + 1`, `0 ≤ δ ≤ 1/4`. -/
lemma delta_le_quarter (P : CutoffParams) {c : ℝ} (hc : (8 * P.Kδ) ^ 2 + 1 ≤ c) : delta P c ≤ 1 / 4 := by
  have hK := P.Kδ_pos
  have hc1 : 1 ≤ c := by nlinarith [sq_nonneg (8 * P.Kδ)]
  have := delta_le P hc1
  refine this.trans ?_
  have hc0 : 0 < c := by linarith
  have hs : 8 * P.Kδ ≤ √c := by
    apply Real.le_sqrt_of_sq_le; linarith
  have hsq : 0 < √c := Real.sqrt_pos.mpr hc0
  rw [div_le_iff₀ hsq]; nlinarith

/-! ### 2. `M_c` calculus over an `OuterStripDatum` -/

/-- Exact CFU coordinate `M_c(x) = c' N(x) + δφ_δ(x)/(2π)` for an arbitrary `OuterStripDatum`
(`cts:Mc-scales`, `ctu:strip`). -/
noncomputable def McOf (D : OuterStripDatum) (P : CutoffParams) (c x : ℝ) : ℝ :=
  c * cumulN x + D.dphi (delta P c) x / (2 * π)

/-- Shifted reference quantiles `χ^sh_a` (`a ≥ 1`) for an arbitrary `OuterStripDatum`
(`cts:Mc-scales`, `ctu:strip`). -/
noncomputable def chiShOf (D : OuterStripDatum) (P : CutoffParams) (c a : ℝ) : ℝ :=
  sInf {x : ℝ | xiStar ≤ x ∧ a - 1 / 4 ≤ McOf D P c x}

lemma continuousOn_McOf (D : OuterStripDatum) (P : CutoffParams) (c : ℝ) :
    ContinuousOn (McOf D P c) (Ici xiStar) := by
  unfold McOf
  exact (continuousOn_const.mul continuousOn_cumulN).add
    ((continuousOn_dphiOf D _).div_const _)

lemma continuousOn_Mc (P : CutoffParams) (c : ℝ) : ContinuousOn (Mc P c) (Ici xiStar) :=
  continuousOn_McOf virasoroOuterStripDatum P c

lemma McOf_xiStar (D : OuterStripDatum) (P : CutoffParams) (c : ℝ) : McOf D P c xiStar = 0 := by
  unfold McOf
  rw [cumulN_xiStar, dphiOf_xiStar]; simp

lemma Mc_xiStar (P : CutoffParams) (c : ℝ) : Mc P c xiStar = 0 :=
  McOf_xiStar virasoroOuterStripDatum P c

lemma hasDerivAt_McOf (D : OuterStripDatum) (P : CutoffParams) (c : ℝ) {x : ℝ} (hx : xiStar < x) :
    HasDerivAt (McOf D P c) (c * rhoU x / 2 + deriv (D.dphi (delta P c)) x / (2 * π)) x := by
  unfold McOf
  have h1 := (hasDerivAt_cumulN hx).const_mul c
  have h2 := (hasDerivAt_dphiOf D (δ := delta P c) hx).div_const (2 * π)
  refine (h1.add h2).congr_deriv ?_
  ring

lemma hasDerivAt_Mc (P : CutoffParams) (c : ℝ) {x : ℝ} (hx : xiStar < x) :
    HasDerivAt (Mc P c) (c * rhoU x / 2 + deriv (dphi (delta P c)) x / (2 * π)) x :=
  hasDerivAt_McOf virasoroOuterStripDatum P c hx

lemma deriv_McOf (D : OuterStripDatum) (P : CutoffParams) (c : ℝ) {x : ℝ} (hx : xiStar < x) :
    deriv (McOf D P c) x = c * rhoU x / 2 + deriv (D.dphi (delta P c)) x / (2 * π) :=
  (hasDerivAt_McOf D P c hx).deriv

lemma deriv_Mc (P : CutoffParams) (c : ℝ) {x : ℝ} (hx : xiStar < x) :
    deriv (Mc P c) x = c * rhoU x / 2 + deriv (dphi (delta P c)) x / (2 * π) :=
  deriv_McOf virasoroOuterStripDatum P c hx

lemma hasDerivAt_deriv_McOf (D : OuterStripDatum) (P : CutoffParams) (c : ℝ) {x : ℝ} (hx : xiStar < x) :
    HasDerivAt (deriv (McOf D P c))
      (c * rhoUDeriv x / 2 + deriv (deriv (D.dphi (delta P c))) x / (2 * π)) x := by
  have heq : deriv (McOf D P c) =ᶠ[𝓝 x]
      fun y => c * rhoU y / 2 + deriv (D.dphi (delta P c)) y / (2 * π) :=
    (show ∀ᶠ y in 𝓝 x, xiStar < y from Ioi_mem_nhds hx).mono fun y hy => deriv_McOf D P c hy
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have h1 := ((hasDerivAt_rhoU hx).const_mul c).div_const 2
  have h2 := (differentiableAt_deriv_dphiOf D (δ := delta P c) hx).hasDerivAt.div_const (2 * π)
  refine (h1.add h2).congr_deriv ?_
  ring

lemma hasDerivAt_deriv_Mc (P : CutoffParams) (c : ℝ) {x : ℝ} (hx : xiStar < x) :
    HasDerivAt (deriv (Mc P c))
      (c * rhoUDeriv x / 2 + deriv (deriv (dphi (delta P c))) x / (2 * π)) x :=
  hasDerivAt_deriv_McOf virasoroOuterStripDatum P c hx

lemma deriv_deriv_McOf (D : OuterStripDatum) (P : CutoffParams) (c : ℝ) {x : ℝ} (hx : xiStar < x) :
    deriv (deriv (McOf D P c)) x = c * rhoUDeriv x / 2 + deriv (deriv (D.dphi (delta P c))) x / (2 * π) :=
  (hasDerivAt_deriv_McOf D P c hx).deriv

lemma deriv_deriv_Mc (P : CutoffParams) (c : ℝ) {x : ℝ} (hx : xiStar < x) :
    deriv (deriv (Mc P c)) x = c * rhoUDeriv x / 2 + deriv (deriv (dphi (delta P c))) x / (2 * π) :=
  deriv_deriv_McOf virasoroOuterStripDatum P c hx

/-! ### 3. The first crossing -/

lemma dphiOf_abs_le_all (D : OuterStripDatum) :
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ δ x : ℝ, xiStar ≤ x → |D.dphi δ x| ≤ C0 := by
  obtain ⟨C0, hC0, hd⟩ := dphiOf_abs_le D
  refine ⟨C0, hC0, fun δ x hx => ?_⟩
  rcases hx.eq_or_lt with rfl | hx
  · rw [dphiOf_xiStar, abs_zero]; exact hC0.le
  · exact hd δ x hx

lemma dphi_abs_le_all : ∃ C0 : ℝ, 0 < C0 ∧ ∀ δ x : ℝ, xiStar ≤ x → |dphi δ x| ≤ C0 :=
  dphiOf_abs_le_all virasoroOuterStripDatum

/-- **First crossing** over an `OuterStripDatum` (`cts:Mc-scales`, `ctu:strip`): `χ^sh_a` is a point `> ξ_*` with
`M_c(χ^sh_a) = a - 1/4`, and `M_c < a - 1/4` before it. -/
theorem chiShOf_spec_half (D : OuterStripDatum) (P : CutoffParams) {c a : ℝ} (hc : 0 < c) (ha : 1 / 2 ≤ a) :
    xiStar < chiShOf D P c a ∧ McOf D P c (chiShOf D P c a) = a - 1 / 4 ∧
      ∀ x : ℝ, xiStar ≤ x → x < chiShOf D P c a → McOf D P c x < a - 1 / 4 := by
  obtain ⟨C0, hC0, hd⟩ := dphiOf_abs_le_all D
  set S : Set ℝ := {x : ℝ | xiStar ≤ x ∧ a - 1 / 4 ≤ McOf D P c x} with hS
  have hne : S.Nonempty := by
    set M : ℝ := C0 / (2 * π) with hM
    have hM0 : 0 ≤ M := by positivity
    have hq : 1 / 4 ≤ a + M := by linarith
    obtain ⟨hx, hN⟩ := chiQuantile_spec hc hq
    refine ⟨chiQuantile c (a + M), hx, ?_⟩
    have h1 := hd (delta P c) _ hx
    have h2 : -M ≤ D.dphi (delta P c) (chiQuantile c (a + M)) / (2 * π) := by
      rw [hM, ← neg_div]
      exact div_le_div_of_nonneg_right (abs_le.mp h1).1 (by positivity)
    unfold McOf
    linarith
  have hbdd : BddBelow S := ⟨xiStar, fun x hx => hx.1⟩
  have hclosed : IsClosed S := by
    have := (continuousOn_McOf D P c).preimage_isClosed_of_isClosed (isClosed_Ici (a := xiStar))
      (isClosed_Ici (a := a - 1 / 4))
    convert this using 1
    ext x; simp [hS]
  have hmem : sInf S ∈ S := hclosed.csInf_mem hne hbdd
  have hxge : xiStar ≤ chiShOf D P c a := hmem.1
  have hMge : a - 1 / 4 ≤ McOf D P c (chiShOf D P c a) := hmem.2
  have hlt : xiStar < chiShOf D P c a := by
    refine lt_of_le_of_ne hxge fun h => ?_
    rw [← h, McOf_xiStar] at hMge
    linarith
  have hbefore : ∀ x : ℝ, xiStar ≤ x → x < chiShOf D P c a → McOf D P c x < a - 1 / 4 := by
    intro x hx hxl
    by_contra hcon
    push Not at hcon
    have : chiShOf D P c a ≤ x := csInf_le hbdd ⟨hx, hcon⟩
    linarith
  refine ⟨hlt, le_antisymm ?_ hMge, hbefore⟩
  by_contra hcon
  push Not at hcon
  have hca : ContinuousAt (McOf D P c) (chiShOf D P c a) :=
    (continuousOn_McOf D P c).continuousAt (Ici_mem_nhds hlt)
  have hev : ∀ᶠ y in 𝓝 (chiShOf D P c a), a - 1 / 4 < McOf D P c y :=
    hca.eventually (lt_mem_nhds hcon)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  set y : ℝ := chiShOf D P c a - min (ε / 2) ((chiShOf D P c a - xiStar) / 2) with hy
  have hm1 : 0 < min (ε / 2) ((chiShOf D P c a - xiStar) / 2) := lt_min (by linarith) (by linarith)
  have hm2 : min (ε / 2) ((chiShOf D P c a - xiStar) / 2) ≤ ε / 2 := min_le_left _ _
  have hm3 : min (ε / 2) ((chiShOf D P c a - xiStar) / 2) ≤ (chiShOf D P c a - xiStar) / 2 := min_le_right _ _
  have hyd : dist y (chiShOf D P c a) < ε := by
    rw [Real.dist_eq, hy, sub_sub_cancel_left, abs_neg, abs_of_pos hm1]; linarith
  have h1 := hball hyd
  have h2 : McOf D P c y < a - 1 / 4 := hbefore y (by rw [hy]; linarith) (by rw [hy]; linarith)
  linarith

/-- **First crossing**: `χ^sh_a` is a point `> ξ_*` with `M_c(χ^sh_a) = a - 1/4`, and `M_c < a - 1/4` before it. -/
theorem chiSh_spec_half (P : CutoffParams) {c a : ℝ} (hc : 0 < c) (ha : 1 / 2 ≤ a) :
    xiStar < chiSh P c a ∧ Mc P c (chiSh P c a) = a - 1 / 4 ∧
      ∀ x : ℝ, xiStar ≤ x → x < chiSh P c a → Mc P c x < a - 1 / 4 :=
  chiShOf_spec_half virasoroOuterStripDatum P hc ha

theorem chiShOf_spec (D : OuterStripDatum) (P : CutoffParams) {c a : ℝ} (hc : 0 < c) (ha : 1 ≤ a) :
    xiStar < chiShOf D P c a ∧ McOf D P c (chiShOf D P c a) = a - 1 / 4 ∧
      ∀ x : ℝ, xiStar ≤ x → x < chiShOf D P c a → McOf D P c x < a - 1 / 4 :=
  chiShOf_spec_half D P hc (by linarith)

theorem chiSh_spec (P : CutoffParams) {c a : ℝ} (hc : 0 < c) (ha : 1 ≤ a) :
    xiStar < chiSh P c a ∧ Mc P c (chiSh P c a) = a - 1 / 4 ∧
      ∀ x : ℝ, xiStar ≤ x → x < chiSh P c a → Mc P c x < a - 1 / 4 :=
  chiShOf_spec virasoroOuterStripDatum P hc ha

/-! ### 4. Two-sided bound on `c' N(χ^sh_a)` -/

/-- For an arbitrary `OuterStripDatum`, `c` large and all `a ≥ 1`, at `x = χ^sh_a`: `ξ_* < x`, `M_c(x) = a - 1/4`
and `(a-1/4)/2 ≤ c N(x) ≤ (3/2)(a-1/4)` (`cts:Mc-scales`, `ctu:strip`). -/
theorem quantile_N_boundsOf (D : OuterStripDatum) (P : CutoffParams) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ a : ℝ, 1 ≤ a →
      xiStar < chiShOf D P c a ∧ McOf D P c (chiShOf D P c a) = a - 1 / 4 ∧
        (a - 1 / 4) / 2 ≤ c * cumulN (chiShOf D P c a) ∧ c * cumulN (chiShOf D P c a) ≤ 3 / 2 * (a - 1 / 4) := by
  obtain ⟨C0, hC0, hd⟩ := dphiOf_abs_le_all D
  obtain ⟨C1, hC1, hs⟩ := dphiOf_abs_le_sqrt D
  have hpi := Real.pi_pos
  refine ⟨max ((8 * P.Kδ) ^ 2 + 1) (9 * C0 / (2 * π) * (4 * C1 / (3 * π)) ^ 4 + 1), ?_, fun c hc a ha => ?_⟩
  · have := P.Kδ_pos
    refine le_trans ?_ (le_max_left _ _)
    nlinarith [sq_nonneg (8 * P.Kδ)]
  have hcK : (8 * P.Kδ) ^ 2 + 1 ≤ c := (le_max_left _ _).trans hc
  have hcC : 9 * C0 / (2 * π) * (4 * C1 / (3 * π)) ^ 4 + 1 ≤ c := (le_max_right _ _).trans hc
  have hK := P.Kδ_pos
  have hc1 : 1 ≤ c := by nlinarith [sq_nonneg (8 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  have hδ0 := delta_nonneg P hc1
  have hδ1 : delta P c ≤ 1 := (delta_le_quarter P hcK).trans (by norm_num)
  obtain ⟨hlt, hM, -⟩ := chiShOf_spec D P hc0 ha
  set x := chiShOf D P c a with hx
  set r := x - xiStar with hr
  have hr0 : 0 < r := sub_pos.mpr hlt
  have hMc : c * cumulN x + D.dphi (delta P c) x / (2 * π) = a - 1 / 4 := hM
  have hA : (3 : ℝ) / 4 ≤ a - 1 / 4 := by linarith
  have hH : |D.dphi (delta P c) x| / (2 * π) ≤ (a - 1 / 4) / 2 := by
    by_cases hbig : C0 / π ≤ a - 1 / 4
    · have h1 := hd (delta P c) x hlt.le
      calc |D.dphi (delta P c) x| / (2 * π) ≤ C0 / (2 * π) := div_le_div_of_nonneg_right h1 (by positivity)
        _ = (C0 / π) / 2 := by field_simp
        _ ≤ (a - 1 / 4) / 2 := by linarith
    · push Not at hbig
      have h1 := hd (delta P c) x hlt.le
      have hN2 : r ^ 2 / 3 ≤ cumulN x := by
        have := cumulN_ge_sq_div_three (r := r) hr0.le
        rwa [hr, add_sub_cancel] at this
      have hdp : -(C0 / (2 * π)) ≤ D.dphi (delta P c) x / (2 * π) := by
        rw [← neg_div]
        exact div_le_div_of_nonneg_right (abs_le.mp h1).1 (by positivity)
      have hcN : c * cumulN x < 3 * C0 / (2 * π) := by
        have e : 3 * C0 / (2 * π) = C0 / π + C0 / (2 * π) := by field_simp; ring
        linarith [hdp, hMc, hbig, e]
      have hr2 : r ^ 2 < 9 * C0 / (2 * π) / c := by
        rw [lt_div_iff₀ hc0]
        have h8 : c * (r ^ 2 / 3) ≤ c * cumulN x := mul_le_mul_of_nonneg_left hN2 hc0.le
        have e : 9 * C0 / (2 * π) = 3 * (3 * C0 / (2 * π)) := by ring
        have e2 : r ^ 2 * c = 3 * (c * (r ^ 2 / 3)) := by ring
        rw [e, e2]
        linarith [h8, hcN]
      have hq : (0 : ℝ) < (3 * π / (4 * C1)) ^ 4 := by positivity
      have hr3 : r ^ 2 < (3 * π / (4 * C1)) ^ 4 := by
        refine hr2.trans_le ?_
        rw [div_le_iff₀ hc0]
        have e1 : (3 * π / (4 * C1)) ^ 4 * (9 * C0 / (2 * π) * (4 * C1 / (3 * π)) ^ 4) =
            9 * C0 / (2 * π) := by
          rw [mul_comm (9 * C0 / (2 * π)), ← mul_assoc, ← mul_pow]
          have : 3 * π / (4 * C1) * (4 * C1 / (3 * π)) = 1 := by field_simp
          rw [this]; simp
        have e2 : 0 ≤ 9 * C0 / (2 * π) * (4 * C1 / (3 * π)) ^ 4 := by positivity
        nlinarith [e1, hcC, e2, hq]
      have hsr : √r < 3 * π / (4 * C1) := by
        have : r < (3 * π / (4 * C1)) ^ 2 := by
          have h4 : (3 * π / (4 * C1)) ^ 4 = ((3 * π / (4 * C1)) ^ 2) ^ 2 := by ring
          rw [h4] at hr3
          exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hr3
        calc √r < √((3 * π / (4 * C1)) ^ 2) := Real.sqrt_lt_sqrt hr0.le this
          _ = 3 * π / (4 * C1) := Real.sqrt_sq (by positivity)
      have h5 := hs (delta P c) x hδ0 hδ1 hlt
      have h6 : |D.dphi (delta P c) x| < 3 * π / 4 := by
        calc |D.dphi (delta P c) x| ≤ C1 * √r := h5
          _ < C1 * (3 * π / (4 * C1)) := mul_lt_mul_of_pos_left hsr hC1
          _ = 3 * π / 4 := by field_simp
      calc |D.dphi (delta P c) x| / (2 * π) ≤ (3 * π / 4) / (2 * π) :=
            div_le_div_of_nonneg_right h6.le (by positivity)
        _ = 3 / 8 := by field_simp; ring
        _ ≤ (a - 1 / 4) / 2 := by linarith
  have h7 := abs_le.mp (show |D.dphi (delta P c) x / (2 * π)| ≤ (a - 1 / 4) / 2 by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]; exact hH)
  refine ⟨hlt, hM, ?_, ?_⟩ <;> linarith [h7.1, h7.2]

/-- For `c` large and all `a ≥ 1`, at `x = χ^sh_a`: `ξ_* < x`, `M_c(x) = a - 1/4` and
`(a-1/4)/2 ≤ c N(x) ≤ (3/2)(a-1/4)` (the phase `δφ_δ/(2π)` is at most half of `a - 1/4`). -/
theorem quantile_N_bounds (P : CutoffParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ a : ℝ, 1 ≤ a →
    xiStar < chiSh P c a ∧ Mc P c (chiSh P c a) = a - 1 / 4 ∧
      (a - 1 / 4) / 2 ≤ c * cumulN (chiSh P c a) ∧ c * cumulN (chiSh P c a) ≤ 3 / 2 * (a - 1 / 4) :=
  quantile_N_boundsOf virasoroOuterStripDatum P

end FormalResearch.ModularBootstrap.FiveTerm.UpperE1
